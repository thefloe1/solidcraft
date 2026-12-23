//! Altium Designer PCB import (`.PcbDoc`): the board read into the same board structure the KiCad
//! reader fills ([`KicadBoard`]), so the substrate, copper, silkscreen and component models are
//! built by the one board pipeline (`kicad_in::build_board`).
//!
//! A `.PcbDoc` is a Compound File Binary container (the public [MS-CFB] format) of streams such
//! as `Board6/Data`, `Components6/Data`, `Pads6/Data` and `Tracks6/Data`. Altium does not publish
//! the record layouts; the offsets read here come from the author's own reading of boards.
//! Coordinates are Altium's internal unit (1/10000 mil) with Y up; the board structure keeps
//! KiCad's convention (Y down for items, see [`KicadBoard`]), so every Y is negated on the way in.
//!
//! What comes in: the board outline (lines and arcs) and board cutouts; tracks, arcs, fills and
//! solid regions (polygon pours included) on copper layers, internal planes as whole-board copper
//! (or their split-plane polygons); pads (round, oval, rectangle, rounded rectangle, octagon as a
//! rounded rectangle) with their drills; vias (as through vias); silkscreen lines, arcs, fills and
//! regions; each component's embedded STEP models, placed as Altium places them, and its
//! extruded bodies; pad slots and custom pad shapes; the solder mask with its openings; and
//! rigid-flex regions with their bending lines. Not read yet: text, blind and buried vias, and
//! plane clearances.
//!
//! The file is untrusted: the container's chains are bounded by its own sector count, every read
//! is checked, and the item counts are capped.

use std::collections::{BTreeMap, HashMap};
use std::io::Read;
use std::path::Path;

use cad_geom::det::DetMath;
use cad_values::Seg2;
use solidcraft_geom::prelude::*;

use crate::kicad_in::{
    self, KicadBoard, KicadFootprint, KicadImport, KicadLoader, KicadModel, KicadModelFile, KicadOptions, KicadPad, KicadStroke, KicadVia, KicadZone,
};
use crate::{IoError, Result};

/// The largest `.PcbDoc` read, in bytes.
pub const MAX_ALTIUM_BYTES: usize = 512 << 20;
/// The largest embedded model unpacked, in bytes.
const MAX_MODEL_BYTES: usize = 128 << 20;
/// All embedded models unpacked together, in bytes.
const MAX_MODELS_TOTAL: usize = 1 << 30;
/// The most records of one kind read; the rest are skipped with a warning.
const MAX_RECORDS: usize = 500_000;
/// The most vertices of one region or outline.
const MAX_VERTICES: usize = 200_000;
/// Millimetres in one Altium internal unit (1/10000 mil).
const IU_MM: f64 = 0.0254 / 10_000.0;
/// Chord tolerance of arcs drawn as polylines, mm.
const ARC_TOLERANCE: f64 = 0.01;
/// How far a drawn circle (a pad, a via, a hole, a trace's round end) may be off the true one (mm):
/// a board has thousands, and their points are most of its triangles.
const CIRCLE_ERROR: f64 = 0.005;
/// The scheme of an embedded model's path: `altium://<index>/<name>`.
const MODEL_SCHEME: &str = "altium://";

// Altium layer numbers.
const L_TOP: u8 = 1;
const L_BOTTOM: u8 = 32;
const L_TOP_OVERLAY: u8 = 33;
const L_BOTTOM_OVERLAY: u8 = 34;
const L_TOP_SOLDER: u8 = 37;
const L_BOTTOM_SOLDER: u8 = 38;
const L_MULTI: u8 = 74;
const NO_COMPONENT: u16 = 0xFFFF;

/// Is this an Altium PCB document (`.PcbDoc`, any case)?
pub fn is_altium_path(path: &str) -> bool {
    Path::new(path).extension().and_then(|e| e.to_str()).is_some_and(|e| e.eq_ignore_ascii_case("pcbdoc"))
}

/// Read an Altium `.PcbDoc` and build it as a board import.
pub fn read_altium(bytes: &[u8], file: &str, options: &KicadOptions) -> Result<KicadImport> {
    let (board, models) = parse_altium_board(bytes, file, options)?;
    let mut load = |path: &str| -> std::result::Result<KicadModelFile, String> {
        let index = path
            .strip_prefix(MODEL_SCHEME)
            .and_then(|rest| rest.split('/').next())
            .and_then(|i| i.parse::<usize>().ok())
            .ok_or_else(|| "not an embedded model".to_string())?;
        let bytes = models.get(index).cloned().ok_or_else(|| "the embedded model is missing".to_string())?;
        Ok(KicadModelFile { path: path.to_string(), bytes })
    };
    let load: KicadLoader<'_> = &mut load;
    kicad_in::build_board(board, file, options, load)
}

/// Does the pad's mask margin close its opening? A margin that takes in half the pad's width or
/// more leaves none: Altium covers a pad whole with one of -2.54 m.
fn mask_closed(pad: &KicadPad) -> bool {
    let width = if pad.custom.is_empty() {
        pad.size[0].min(pad.size[1])
    } else {
        let extent = |axis: usize| {
            let (low, high) =
                pad.custom.iter().flatten().filter_map(|p| p.get(axis)).fold((f64::INFINITY, f64::NEG_INFINITY), |(l, h), v| (l.min(*v), h.max(*v)));
            high - low
        };
        extent(0).min(extent(1))
    };
    let margin = pad.solder_mask_margin.unwrap_or(0.0);
    margin < 0.0 && width + 2.0 * margin <= 0.0
}

/// The board and its embedded models' STEP text (by the index its model paths name).
pub fn parse_altium_board(bytes: &[u8], file: &str, options: &KicadOptions) -> Result<(KicadBoard, Vec<Vec<u8>>)> {
    if bytes.len() > MAX_ALTIUM_BYTES {
        return Err(IoError::Invalid(format!("Altium PCB file too large (limit {} MB)", MAX_ALTIUM_BYTES >> 20)));
    }
    let cfb = Cfb::open(bytes)?;
    let mut warnings = Vec::new();
    let board_props = cfb.read("Board6/Data").and_then(|d| text_records(&d).into_iter().next()).map(|r| props(&r)).unwrap_or_default();
    if board_props.is_empty() {
        return Err(IoError::Invalid("not an Altium PCB document (no Board6 record)".into()));
    }

    // Copper layers in stack order: Altium layer number -> the board's layer name.
    let stack = layer_stack(&board_props);
    let mut names: HashMap<u8, String> = HashMap::new();
    let mut inner = 0u32;
    for layer in &stack {
        let name = match *layer {
            L_TOP => "F.Cu".to_string(),
            L_BOTTOM => "B.Cu".to_string(),
            _ => {
                inner += 1;
                format!("In{inner}.Cu")
            }
        };
        names.insert(*layer, name);
    }
    let (thickness, depths) = stack_depths(&board_props, &stack);
    let inner_layers: Vec<(u32, f64)> = stack
        .iter()
        .filter_map(|l| {
            names
                .get(l)
                .and_then(|n| n.strip_prefix("In"))
                .and_then(|n| n.strip_suffix(".Cu"))
                .and_then(|n| n.parse().ok())
                .zip(depths.get(l).copied())
        })
        .collect();
    // Each inner layer's foil, so a thin one stays inside the laminate round it.
    let copper_thicknesses: Vec<(String, f64)> = stack
        .iter()
        .filter_map(|l| {
            let name = names.get(l).filter(|n| n.starts_with("In"))?;
            let foil = unit_mm(board_props.get(&format!("LAYER{l}COPTHICK")));
            kicad_in::COPPER_THICKNESS_RANGE.contains(&foil).then(|| (name.clone(), foil))
        })
        .collect();

    let color = options.color.map(|c| [c[0] as f32 / 255.0, c[1] as f32 / 255.0, c[2] as f32 / 255.0]).unwrap_or(kicad_in::DEFAULT_BOARD_COLOR);
    let mut board = KicadBoard {
        name: Path::new(file).file_stem().and_then(|n| n.to_str()).filter(|n| !n.trim().is_empty()).unwrap_or("PCB").to_string(),
        thickness,
        outlines: Vec::new(),
        outline_profiles: Vec::new(),
        footprints: Vec::new(),
        tracks: Vec::new(),
        vias: Vec::new(),
        zones: Vec::new(),
        graphics: Vec::new(),
        texts: Vec::new(),
        drills: Vec::new(),
        embedded_files: Vec::new(),
        inner_layers,
        // Each pad and via has its own margin, and the mask is a layer of its own (`mask`).
        mask_margin: 0.0,
        mask_thickness: [kicad_in::MASK_DEPTH_DEFAULT; 2],
        mask_min_width: false,
        copper_thicknesses,
        copper_finish: None,
        // Altium draws every line with round ends.
        round_silk: true,
        // ...and its tracks too, into the pads they end on.
        traces_into_pads: true,
        group_parts: true,
        curves: kicad_in::Curves { error: Some(CIRCLE_ERROR) },
        mask: None,
        layer_names: source_layer_names(&board_props, &names),
        bodies: Vec::new(),
        color,
        warnings: Vec::new(),
        bends: Vec::new(),
        stiffeners: Vec::new(),
    };

    // Board outline and cutouts, as Edge.Cuts strokes in the board file's frame.
    let mut segments: Vec<Seg2> = Vec::new();
    let outline = vertices(&board_props);
    for stroke in outline_strokes(&outline) {
        kicad_in::push_stroke_segments(&stroke, &kicad_in::board_to_world(), &mut segments)?;
    }
    let outline_polygon: Vec<[f64; 2]> = outline.iter().map(|v| [v.x, -v.y]).collect();

    // Components: designators, sides and placements.
    let components = read_components(&cfb, &mut warnings);
    let designators = read_designators(&cfb);
    let designator = |index: u16| -> String {
        designators.get(&index).cloned().or_else(|| components.get(index as usize).map(|c| c.designator.clone())).unwrap_or_default()
    };
    let copper_name = |layer: u8| names.get(&layer).cloned();
    let silk_name = |layer: u8| match layer {
        L_TOP_OVERLAY => Some("F.SilkS".to_string()),
        L_BOTTOM_OVERLAY => Some("B.SilkS".to_string()),
        _ => None,
    };

    // Tracks.
    for (kind, g) in simple_records(&cfb.read("Tracks6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        if kind != 4 || g.len() < 33 {
            continue;
        }
        let layer = g[0];
        let (Some(x1), Some(y1), Some(x2), Some(y2), Some(w)) = (i32_at(&g, 13), i32_at(&g, 17), i32_at(&g, 21), i32_at(&g, 25), i32_at(&g, 29))
        else {
            continue;
        };
        let points = vec![[mm(x1), -mm(y1)], [mm(x2), -mm(y2)]];
        let width = mm(w).abs();
        if let Some(name) = copper_name(layer) {
            board.tracks.push(KicadStroke { circular: None, layer: name, points, closed: false, filled: true, width });
        } else if let Some(name) = silk_name(layer) {
            board.graphics.push(KicadStroke { circular: None, layer: name, points, closed: false, filled: false, width });
        }
    }

    // Arcs.
    for (kind, g) in simple_records(&cfb.read("Arcs6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        if kind != 1 || g.len() < 45 {
            continue;
        }
        let layer = g[0];
        let (Some(cx), Some(cy), Some(r), Some(sa), Some(ea), Some(w)) =
            (i32_at(&g, 13), i32_at(&g, 17), i32_at(&g, 21), f64_at(&g, 25), f64_at(&g, 33), i32_at(&g, 41))
        else {
            continue;
        };
        let Some(points) = arc_points([mm(cx), mm(cy)], mm(r).abs(), sa, ea) else { continue };
        let points: Vec<[f64; 2]> = points.into_iter().map(|p| [p[0], -p[1]]).collect();
        let width = mm(w).abs();
        if let Some(name) = copper_name(layer) {
            board.tracks.push(KicadStroke { circular: None, layer: name, points, closed: false, filled: true, width });
        } else if let Some(name) = silk_name(layer) {
            board.graphics.push(KicadStroke { circular: None, layer: name, points, closed: false, filled: false, width });
        }
    }

    // Fills: rotated rectangles.
    for (kind, g) in simple_records(&cfb.read("Fills6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        if kind != 6 || g.len() < 37 {
            continue;
        }
        let layer = g[0];
        let (Some(x1), Some(y1), Some(x2), Some(y2), Some(rot)) = (i32_at(&g, 13), i32_at(&g, 17), i32_at(&g, 21), i32_at(&g, 25), f64_at(&g, 29))
        else {
            continue;
        };
        let ring = fill_ring([mm(x1), mm(y1)], [mm(x2), mm(y2)], rot);
        if let Some(name) = copper_name(layer) {
            board.zones.push(KicadZone { layer: name, contours: vec![ring] });
        } else if let Some(name) = silk_name(layer) {
            board.graphics.push(KicadStroke { circular: None, layer: name, points: ring, closed: true, filled: true, width: 0.0 });
        }
    }

    // Regions: copper pours and solid regions, board cutouts, silkscreen regions. A region a pad
    // names (`PADINDEX`, counted from 1) is that pad's custom shape: it is kept for the pad.
    let mut custom_shapes: BTreeMap<usize, (u8, Vec<[f64; 2]>)> = BTreeMap::new();
    for (_, g) in simple_records(&cfb.read("Regions6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        let Some(region) = read_region(&g) else { continue };
        if region.props.get("ISBOARDCUTOUT").is_some_and(|v| v.eq_ignore_ascii_case("TRUE")) {
            if let Some(outer) = region.rings.first() {
                let points: Vec<[f64; 2]> = outer.iter().map(|p| [p[0], -p[1]]).collect();
                let stroke = KicadStroke { circular: None, layer: "Edge.Cuts".into(), points, closed: true, filled: false, width: 0.0 };
                kicad_in::push_stroke_segments(&stroke, &kicad_in::board_to_world(), &mut segments)?;
            }
            continue;
        }
        if region.props.get("KIND").is_some_and(|k| k != "0") {
            continue;
        }
        let rings: Vec<Vec<[f64; 2]>> = region.rings.iter().map(|r| r.iter().map(|p| [p[0], -p[1]]).collect()).collect();
        let pad = region.props.get("PADINDEX").and_then(|i| i.trim().parse::<usize>().ok()).and_then(|i| i.checked_sub(1));
        if let Some(pad) = pad
            && matches!(region.layer, L_TOP | L_BOTTOM)
            && let Some(outer) = rings.first()
        {
            custom_shapes.insert(pad, (region.layer, outer.clone()));
            continue;
        }
        if let Some(name) = copper_name(region.layer) {
            board.zones.push(KicadZone { layer: name, contours: rings });
        } else if let Some(name) = silk_name(region.layer)
            && let Some(outer) = rings.into_iter().next()
        {
            board.graphics.push(KicadStroke { circular: None, layer: name, points: outer, closed: true, filled: true, width: 0.0 });
        }
    }

    // Internal planes: their split-plane polygons, else the whole board.
    let mut plane_polygons: HashMap<u8, Vec<Vec<[f64; 2]>>> = HashMap::new();
    for record in text_records(&cfb.read("Polygons6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        let p = props(&record);
        let Some(n) = p.get("LAYER").and_then(|l| l.strip_prefix("PLANE")).and_then(|n| n.parse::<u8>().ok()) else { continue };
        let ring: Vec<[f64; 2]> = vertices(&p).iter().map(|v| [v.x, -v.y]).collect();
        if ring.len() >= 3 {
            plane_polygons.entry(38u8.saturating_add(n)).or_default().push(ring);
        }
    }
    for layer in &stack {
        if !(39..=54).contains(layer) {
            continue;
        }
        let Some(name) = copper_name(*layer) else { continue };
        let contours =
            plane_polygons.remove(layer).unwrap_or_else(|| if outline_polygon.len() >= 3 { vec![outline_polygon.clone()] } else { Vec::new() });
        for contour in contours {
            board.zones.push(KicadZone { layer: name.clone(), contours: vec![contour] });
        }
    }
    if stack.iter().any(|l| (39..=54).contains(l)) {
        warnings.push("internal planes come in as whole copper: their clearances around holes and other nets are not read".into());
    }

    // Vias (all treated as through vias).
    for (kind, g) in simple_records(&cfb.read("Vias6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        if kind != 3 || g.len() < 31 {
            continue;
        }
        let (Some(x), Some(y), Some(d), Some(h)) = (i32_at(&g, 13), i32_at(&g, 17), i32_at(&g, 21), i32_at(&g, 25)) else { continue };
        let (size, drill) = (mm(d).abs(), mm(h).abs());
        if size <= 0.0 {
            continue;
        }
        // The mask covers it on a side whose tenting flag is set (0x20 the top, 0x40 the bottom);
        // where it does not, it opens by the via's own mask expansion.
        let flags = g.get(1).copied().unwrap_or(0x60);
        let tented = [flags & 0x20 != 0, flags & 0x40 != 0];
        let mask_margin = i32_at(&g, 55).map_or(0.0, mm);
        board.vias.push(KicadVia { at: [mm(x), -mm(y)], size, drill, layers: Vec::new(), tented, mask_margin });
    }

    // A rigid-flex board's flex has outer copper of its own where it has no Top or Bottom Layer
    // (an inner layer of its rigid parts): its pads in a solder mask (coverlay) opening on that
    // side are the flex's bare contacts, on its face.
    let flex_outer = flex_outer_copper(&cfb, &board_props);
    let openings = mask_openings(&cfb);
    // The solder mask is a layer of its own over the copper: on the faces the board's stack has it
    // (a rigid-flex board's are set by its regions below), with its drawn openings.
    let stacks = sub_stacks(&board_props);
    board.mask = Some(kicad_in::KicadMask {
        faces: stacks.first().map_or([true, true], |stack| stack_masks(&board_props, stack)),
        openings: openings.clone().map(|side| side.into_iter().map(|ring| ring.into_iter().map(|p| [p[0], -p[1]]).collect()).collect()),
    });
    let exposed = |layer: u8, at: [f64; 2]| -> Option<usize> {
        (0..2).find(|&side| {
            flex_outer[side] == Some(layer) && openings[side].iter().any(|ring| kicad_in::point_in_polygon(cad_values::Vec2::new(at[0], at[1]), ring))
        })
    };

    // Pads: all of them in one footprint at the origin (their positions are the board's).
    let mut pads = Vec::new();
    let mut square_holes = 0usize;
    let pad_data = cfb.read("Pads6/Data").unwrap_or_default();
    for (index, (_, subs)) in multi_records(&pad_data, 6).into_iter().take(MAX_RECORDS).enumerate() {
        let custom = custom_shapes.remove(&index);
        let Some(g) = subs.get(4) else { continue };
        if g.len() < 61 {
            continue;
        }
        let layer = g[0];
        let layers: Vec<String> = match layer {
            L_TOP => vec!["F.Cu".into(), "F.Mask".into()],
            L_BOTTOM => vec!["B.Cu".into(), "B.Mask".into()],
            L_MULTI => vec!["*.Cu".into(), "*.Mask".into()],
            _ if let Some(side) = i32_at(g, 13).zip(i32_at(g, 17)).and_then(|(x, y)| exposed(layer, [mm(x), -mm(y)])) => {
                if side == 0 {
                    vec!["F.Cu".into(), "F.Mask".into()]
                } else {
                    vec!["B.Cu".into(), "B.Mask".into()]
                }
            }
            // Any other pad on an inner layer is that layer's copper, with no mask of its own.
            _ if let Some(name) = copper_name(layer) => vec![name],
            _ => {
                // A pad on no copper layer: only its custom shape, on its own region's layer, can
                // be copper.
                if let Some((region_layer, outline)) = custom
                    && let Some(name) = copper_name(region_layer)
                {
                    board.zones.push(KicadZone { layer: name, contours: vec![outline] });
                }
                continue;
            }
        };
        let (Some(x), Some(y), Some(tsx), Some(tsy), Some(bsx), Some(bsy), Some(hole), Some(rot)) =
            (i32_at(g, 13), i32_at(g, 17), i32_at(g, 21), i32_at(g, 25), i32_at(g, 37), i32_at(g, 41), i32_at(g, 45), f64_at(g, 52))
        else {
            continue;
        };
        let plated = g.get(60).is_some_and(|b| *b != 0);
        let shapes = subs.get(5).and_then(|e| pad_shapes(e));
        // The side whose copper is drawn: a bottom pad's own, otherwise the top's (Altium's layer
        // slot 0 is the top, 31 the bottom).
        let slot = if layer == L_BOTTOM { 31 } else { 0 };
        let (sx, sy, base) =
            if layer == L_BOTTOM { (bsx, bsy, g.get(51).copied().unwrap_or(1)) } else { (tsx, tsy, g.get(49).copied().unwrap_or(1)) };
        let (sx, sy, hole) = (mm(sx).abs(), mm(sy).abs(), mm(hole).abs());
        // A rounded rectangle is kept as a round pad for older readers, with its real shape and
        // corner radius (percent of half the shorter side) in the extension record.
        let rounded = shapes.as_ref().and_then(|e| (e.alternative.get(slot).copied() == Some(9)).then(|| e.corner.get(slot).copied().unwrap_or(0)));
        let (shape, ratio) = match (rounded, base) {
            (Some(percent), _) => ("roundrect", (f64::from(percent) / 200.0).clamp(0.0, 0.5)),
            (None, 1) if (sx - sy).abs() < 1e-6 => ("circle", 0.0),
            (None, 1) => ("oval", 0.0),
            (None, 3) => ("roundrect", 0.15),
            (None, 9) => ("roundrect", 0.25),
            _ => ("rect", 0.0),
        };
        let kind = if hole > 0.0 { if plated { "thru_hole" } else { "np_thru_hole" } } else { "smd" };
        // The drill: round, or a slot, its length along the pad's longer side (then turned by the
        // slot's own rotation). A square hole comes in round.
        let drill = (hole > 0.0).then(|| match shapes.as_ref().map(|e| (e.hole_shape, e.slot_size, e.slot_rotation)) {
            Some((2, other, turn)) if other > 0.0 => {
                let (width, length) = (hole.min(other), hole.max(other));
                let along_x = sx >= sy;
                let quarter = (turn.rem_euclid(180.0) - 90.0).abs() < 45.0;
                if along_x != quarter { [length, width] } else { [width, length] }
            }
            Some((1, _, _)) => {
                square_holes += 1;
                [hole, hole]
            }
            _ => [hole, hole],
        });
        // An unplated pad no larger than its hole is only the hole.
        let layers =
            if kind == "np_thru_hole" && sx.max(sy) <= drill.map_or(0.0, |d| d[0].max(d[1])) * 1.001 { vec!["*.Mask".to_string()] } else { layers };
        // A custom shape: the region's outline in the pad's own frame (KiCad's Y down, unturned).
        let at = [mm(x), -mm(y), rot];
        let custom: Vec<Vec<[f64; 2]>> = custom
            .map(|(_, outline)| {
                let (s, c) = rot.to_radians().det_sin_cos();
                vec![outline.iter().map(|p| [c * (p[0] - at[0]) - s * (p[1] - at[1]), s * (p[0] - at[0]) + c * (p[1] - at[1])]).collect()]
            })
            .unwrap_or_default();
        if !(sx > 0.0 && sy > 0.0) && custom.is_empty() {
            continue;
        }
        let mut pad = KicadPad {
            at,
            size: [sx.max(1e-3), sy.max(1e-3)],
            kind: kind.into(),
            shape: if custom.is_empty() { shape.into() } else { "custom".into() },
            layers,
            drill,
            offset: [0.0, 0.0],
            roundrect_ratio: ratio,
            custom,
            // The solder mask's expansion, its rule's or its own.
            solder_mask_margin: Some(i32_at(g, 90).map_or(0.0, mm)),
        };
        if mask_closed(&pad) {
            pad.layers.retain(|layer| !layer.ends_with(".Mask"));
        }
        pads.push(pad);
    }
    // A custom shape whose pad was not found stays copper.
    for (_, (region_layer, outline)) in custom_shapes {
        if let Some(name) = copper_name(region_layer) {
            board.zones.push(KicadZone { layer: name, contours: vec![outline] });
        }
    }
    if square_holes > 0 {
        warnings.push(format!("{square_holes} square pad holes come in round"));
    }
    board.footprints.push(KicadFootprint {
        reference: String::new(),
        value: String::new(),
        name: "Altium pads".into(),
        fields: Vec::new(),
        uuid: String::new(),
        layer: "F.Cu".into(),
        at: [0.0, 0.0, 0.0],
        models: Vec::new(),
        pads,
        graphics: Vec::new(),
        texts: Vec::new(),
    });

    // Embedded models, unpacked once each and kept once per content.
    let (model_ids, models) = read_models(&cfb, &mut warnings);

    // Component bodies: each STEP body a footprint of its own, carrying its component's designator.
    let mut extruded = 0usize;
    let mut missing = 0usize;
    for (_, g) in simple_records(&cfb.read("ComponentBodies6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        let (Some(comp), Some(plen)) = (u16_at(&g, 7), u32_at(&g, 18)) else { continue };
        let Some(raw) = g.get(22..22usize.saturating_add(plen as usize)) else { continue };
        let p = props(raw);
        let Some(component) = components.get(comp as usize) else { continue };
        if p.get("MODEL.MODELTYPE").map(String::as_str) != Some("1") {
            // An extruded body: its outline raised from its standoff to its overall height, on
            // its component's side (Altium's records hold it as a region's).
            match read_region(&g).and_then(|region| region.rings.into_iter().next()) {
                Some(ring) => board.bodies.push(kicad_in::KicadBody {
                    reference: designator(comp),
                    part: component.pattern.clone(),
                    outline: ring.iter().map(|p| [p[0], -p[1]]).collect(),
                    standoff: unit_mm(p.get("STANDOFFHEIGHT")),
                    height: unit_mm(p.get("OVERALLHEIGHT")),
                    back: component.bottom,
                    color: p
                        .get("BODYCOLOR3D")
                        .and_then(|c| c.trim().parse::<u32>().ok())
                        .map(|c| chip_color(c, &designator(comp), &component.pattern).unwrap_or_else(|| altium_color(c))),
                    turn: if component.bottom { -component.rotation } else { component.rotation },
                }),
                None => extruded += 1,
            }
            continue;
        }
        let Some((index, name)) = p.get("MODELID").and_then(|id| model_ids.get(id)) else {
            missing += 1;
            continue;
        };
        let x = unit_mm(p.get("MODEL.2D.X"));
        let y = unit_mm(p.get("MODEL.2D.Y"));
        let rot = number(p.get("MODEL.2D.ROTATION"));
        let (rx, ry, rz) = (number(p.get("MODEL.3D.ROTX")), number(p.get("MODEL.3D.ROTY")), number(p.get("MODEL.3D.ROTZ")));
        let dz = unit_mm(p.get("MODEL.3D.DZ"));
        // Altium turns the model by X, then Y, then Z plus the part's rotation, on the side the
        // component is on; a bottom part is turned over about X and hangs below the board. In the
        // board pipeline the footprint's angle carries the part's rotation (negated on the back,
        // where the half turn about X comes first) and the model's own angles are KiCad's (each
        // turning the other way).
        let back = component.bottom;
        board.footprints.push(KicadFootprint {
            reference: designator(comp),
            value: String::new(),
            name: component.pattern.clone(),
            fields: Vec::new(),
            uuid: String::new(),
            layer: if back { "B.Cu".into() } else { "F.Cu".into() },
            at: [x, -y, if back { -rot } else { rot }],
            models: vec![KicadModel {
                path: format!("{MODEL_SCHEME}{index}/{name}"),
                at: [0.0, 0.0, dz],
                scale: [1.0, 1.0, 1.0],
                rotate: [-rx, -ry, -rz],
            }],
            pads: Vec::new(),
            graphics: Vec::new(),
            texts: Vec::new(),
        });
    }
    if extruded > 0 {
        warnings.push(format!("{extruded} extruded component bodies have no outline that could be read"));
    }
    if missing > 0 {
        warnings.push(format!("{missing} component bodies name a STEP model that is not embedded in the board"));
    }
    if cfb.read("Texts6/Data").is_some_and(|d| !d.is_empty()) {
        warnings.push("text (designators and strings) is not imported yet".into());
    }

    // Rigid-flex: the board regions' layer stacks and bending lines.
    rigid_flex(&cfb, &board_props, &names, &mut board, &mut warnings);

    // Outline profiles and drills, as the KiCad reader finishes a board.
    board.warnings = warnings;
    board.outline_profiles = kicad_in::join_outline_segments(segments, &mut board.warnings);
    if board.outline_profiles.len() > kicad_in::MAX_OUTLINE_LOOPS {
        return Err(IoError::Invalid("Altium board outline has too many loops".into()));
    }
    board.outlines = board.outline_profiles.iter().map(|l| l.polyline(kicad_in::CURVE_TOLERANCE).iter().map(|p| [p.x, p.y]).collect()).collect();
    board.drills = kicad_in::board_drills(&board);
    Ok((board, models))
}

/// What a pad's extension record (Pads6's sixth part) adds: per layer slot (0 the top, 31 the
/// bottom) its alternative shape (9 a rounded rectangle) and corner radius (percent of half the
/// shorter side), and the hole's shape (0 round, 1 square, 2 slot) with a slot's other size (mm)
/// and rotation (degrees).
struct PadShapes {
    alternative: Vec<u8>,
    corner: Vec<u8>,
    hole_shape: u8,
    slot_size: f64,
    slot_rotation: f64,
}

fn pad_shapes(e: &[u8]) -> Option<PadShapes> {
    if e.len() < 596 {
        return None;
    }
    Some(PadShapes {
        alternative: e.get(532..564)?.to_vec(),
        corner: e.get(564..596)?.to_vec(),
        hole_shape: *e.get(262)?,
        slot_size: mm(i32_at(e, 263)?).abs(),
        slot_rotation: f64_at(e, 267).unwrap_or(0.0),
    })
}

// ---------------------------------------------------------------- components and models

struct Component {
    designator: String,
    pattern: String,
    bottom: bool,
    rotation: f64,
}

fn read_components(cfb: &Cfb<'_>, warnings: &mut Vec<String>) -> Vec<Component> {
    let records = text_records(&cfb.read("Components6/Data").unwrap_or_default());
    if records.len() > MAX_RECORDS {
        warnings.push("additional components were skipped".into());
    }
    records
        .iter()
        .take(MAX_RECORDS)
        .map(|r| {
            let p = props(r);
            Component {
                designator: p.get("SOURCEDESIGNATOR").cloned().unwrap_or_default(),
                pattern: p.get("PATTERN").cloned().unwrap_or_default(),
                bottom: p.get("LAYER").is_some_and(|l| l.eq_ignore_ascii_case("BOTTOM")),
                rotation: number(p.get("ROTATION")),
            }
        })
        .collect()
}

/// The designator printed on the board for each component (by its index): in a multi-channel
/// design the annotated one (`R1_A`), where the component record keeps the schematic's (`R1`).
fn read_designators(cfb: &Cfb<'_>) -> HashMap<u16, String> {
    let wide = wide_strings(&cfb.read("WideStrings6/Data").unwrap_or_default());
    let mut out = HashMap::new();
    let data = cfb.read("Texts6/Data").unwrap_or_default();
    for (kind, subs) in multi_records(&data, 2).into_iter().take(MAX_RECORDS) {
        let (Some(g), Some(s)) = (subs.first(), subs.get(1)) else { continue };
        if kind != 5 || g.len() < 42 || g.get(41).copied().unwrap_or(0) == 0 {
            continue;
        }
        let Some(comp) = u16_at(g, 7) else { continue };
        let mut text = pascal(s);
        if g.len() >= 119
            && let Some(w) = u32_at(g, 115).and_then(|i| wide.get(&i))
            && !w.is_empty()
        {
            text = w.clone();
        }
        let text = text.trim().to_string();
        if !text.is_empty() && !text.starts_with('.') && comp != NO_COMPONENT {
            out.entry(comp).or_insert(text);
        }
    }
    out
}

/// The embedded models: each model id's index into the unpacked models and its file name, and the
/// unpacked STEP files, each content once.
fn read_models(cfb: &Cfb<'_>, warnings: &mut Vec<String>) -> (HashMap<String, (usize, String)>, Vec<Vec<u8>>) {
    let mut ids = HashMap::new();
    let mut models: Vec<Vec<u8>> = Vec::new();
    let mut by_content: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut total = 0usize;
    for (i, record) in text_records(&cfb.read("Models/Data").unwrap_or_default()).into_iter().enumerate().take(MAX_RECORDS) {
        let p = props(&record);
        if !p.get("EMBED").is_some_and(|v| v.eq_ignore_ascii_case("TRUE")) {
            continue;
        }
        let Some(id) = p.get("ID").cloned() else { continue };
        let Some(raw) = cfb.read(&format!("Models/{i}")) else { continue };
        let mut out = Vec::new();
        let read = flate2::read::ZlibDecoder::new(raw.as_slice()).take(MAX_MODEL_BYTES as u64 + 1).read_to_end(&mut out);
        if read.is_err() || out.len() > MAX_MODEL_BYTES {
            warnings.push(format!("{}: the embedded model could not be unpacked", p.get("NAME").cloned().unwrap_or_default()));
            continue;
        }
        let mut name = p.get("NAME").cloned().unwrap_or_else(|| format!("model{i}.step"));
        name = name.replace(['/', '\\'], "_");
        let ext = Path::new(&name).extension().and_then(|e| e.to_str()).unwrap_or("");
        if !ext.eq_ignore_ascii_case("step") && !ext.eq_ignore_ascii_case("stp") {
            name.push_str(".step");
        }
        let index = match by_content.get(&out) {
            Some(index) => *index,
            None => {
                total = total.saturating_add(out.len());
                if total > MAX_MODELS_TOTAL {
                    warnings.push("additional embedded models were skipped (over 1 GB unpacked)".into());
                    break;
                }
                let index = models.len();
                models.push(out.clone());
                by_content.insert(out, index);
                index
            }
        };
        ids.insert(id, (index, name));
    }
    (ids, models)
}

// ---------------------------------------------------------------- rigid-flex

/// The flex's own outer copper layers, top then bottom, where they are inner layers of the board
/// (the flex has no Top or Bottom Layer): the first and last copper of the thinnest stack its
/// board regions use, when they use stacks of different thickness.
fn flex_outer_copper(cfb: &Cfb<'_>, board_props: &BTreeMap<String, String>) -> [Option<u8>; 2] {
    let stacks = sub_stacks(board_props);
    let used: Vec<&SubStack> = simple_records(&cfb.read("BoardRegions/Data").unwrap_or_default())
        .into_iter()
        .take(MAX_RECORDS)
        .filter_map(|(_, g)| read_region(&g))
        .filter_map(|region| {
            let id = region.props.get("LAYERSTACKID")?.trim().to_ascii_uppercase();
            stacks.iter().find(|s| s.id == id)
        })
        .collect();
    let base = used.iter().map(|s| s.thickness()).filter(|t| *t > 0.0).fold(f64::INFINITY, f64::min);
    if !base.is_finite() || !used.iter().any(|s| s.thickness() > base + 1e-6) {
        return [None, None];
    }
    let Some(thinnest) = used.iter().find(|s| (s.thickness() - base).abs() <= 1e-6) else { return [None, None] };
    outer_copper(thinnest, &stack_copper_ids(board_props, thinnest.layers.len()))
}

/// A stack's first and last copper layers (by Altium layer number, `ids` per stack layer), each
/// only when it is an inner layer of the board.
fn outer_copper(stack: &SubStack, ids: &[Option<u8>]) -> [Option<u8>; 2] {
    let copper: Vec<u8> = stack.layers.iter().zip(ids).filter(|(l, _)| l.is_some_and(|(_, c)| c)).filter_map(|(_, id)| *id).collect();
    let inner = |id: Option<&u8>| id.copied().filter(|l| *l != L_TOP && *l != L_BOTTOM);
    [inner(copper.first()), inner(copper.last())]
}

/// Altium's own names for the board's layers (`LAYER{n}NAME`, else its default names), by the
/// board's layer name: copper from `copper` (Altium layer number -> board layer), the overlays
/// and the solder masks.
fn source_layer_names(p: &BTreeMap<String, String>, copper: &HashMap<u8, String>) -> Vec<(String, String)> {
    let fixed = [
        (L_TOP_OVERLAY, "F.SilkS", "Top Overlay"),
        (L_BOTTOM_OVERLAY, "B.SilkS", "Bottom Overlay"),
        (L_TOP_SOLDER, "F.Mask", "Top Solder"),
        (L_BOTTOM_SOLDER, "B.Mask", "Bottom Solder"),
    ];
    let mut layers: Vec<(u8, String, String)> = copper
        .iter()
        .map(|(layer, name)| {
            let default = match *layer {
                L_TOP => "Top Layer".to_string(),
                L_BOTTOM => "Bottom Layer".to_string(),
                n => format!("Mid-Layer {}", n.saturating_sub(1)),
            };
            (*layer, name.clone(), default)
        })
        .chain(fixed.iter().map(|(layer, name, default)| (*layer, (*name).to_string(), (*default).to_string())))
        .collect();
    layers.sort_by_key(|(layer, _, _)| *layer);
    layers
        .into_iter()
        .map(|(layer, name, default)| {
            let own = p.get(&format!("LAYER{layer}NAME")).map(|n| n.trim().to_string()).filter(|n| !n.is_empty());
            (name, own.unwrap_or(default))
        })
        .collect()
}

/// Whether `stack` has solder mask (dielectric type 3) on its top and on its bottom: a mask layer
/// before the stack's first copper layer, or after it.
fn stack_masks(p: &BTreeMap<String, String>, stack: &SubStack) -> [bool; 2] {
    let first_copper = (0..stack.layers.len()).find(|j| p.contains_key(&format!("V9_STACK_LAYER{j}_COPTHICK"))).unwrap_or(0);
    let mut out = [false, false];
    for (j, layer) in stack.layers.iter().enumerate() {
        let mask = p.get(&format!("V9_STACK_LAYER{j}_DIELTYPE")).is_some_and(|t| t.trim() == "3");
        if mask && layer.is_some() {
            out[usize::from(j > first_copper)] = true;
        }
    }
    out
}

/// The solder mask (on a flex, coverlay) openings drawn as fills and regions on the Top and
/// Bottom Solder layers, in the frame pads are placed in (Y down).
fn mask_openings(cfb: &Cfb<'_>) -> [Vec<Vec<[f64; 2]>>; 2] {
    let mut out: [Vec<Vec<[f64; 2]>>; 2] = [Vec::new(), Vec::new()];
    let side = |layer: u8| match layer {
        L_TOP_SOLDER => Some(0),
        L_BOTTOM_SOLDER => Some(1),
        _ => None,
    };
    for (kind, g) in simple_records(&cfb.read("Fills6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        let Some(s) = g.first().copied().and_then(side) else { continue };
        if kind != 6 || g.len() < 37 {
            continue;
        }
        let (Some(x1), Some(y1), Some(x2), Some(y2), Some(rot)) = (i32_at(&g, 13), i32_at(&g, 17), i32_at(&g, 21), i32_at(&g, 25), f64_at(&g, 29))
        else {
            continue;
        };
        out[s].push(fill_ring([mm(x1), mm(y1)], [mm(x2), mm(y2)], rot));
    }
    for (_, g) in simple_records(&cfb.read("Regions6/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        let Some(region) = read_region(&g) else { continue };
        let Some(s) = side(region.layer) else { continue };
        if let Some(outer) = region.rings.first() {
            out[s].push(outer.iter().map(|p| [p[0], -p[1]]).collect());
        }
    }
    out
}

/// One of the board's layer stacks (Altium's sub-stacks): each layer's thickness from the top
/// down, `None` for a layer this stack leaves out, and whether it is a copper layer.
struct SubStack {
    id: String,
    layers: Vec<Option<(f64, bool)>>,
}

/// Each stack layer's Altium layer number when it is a copper layer (the low half of its
/// `LAYERID`; `0xFFFF` is the bottom layer).
fn stack_copper_ids(p: &BTreeMap<String, String>, count: usize) -> Vec<Option<u8>> {
    (0..count)
        .map(|j| {
            let prefix = format!("V9_STACK_LAYER{j}_");
            p.get(&format!("{prefix}COPTHICK"))?;
            let id = p.get(&format!("{prefix}LAYERID"))?.trim().parse::<u32>().ok()? & 0xFFFF;
            if id == 0xFFFF { Some(L_BOTTOM) } else { u8::try_from(id).ok().filter(|l| (1..=L_BOTTOM).contains(l)) }
        })
        .collect()
}

/// How deep each of the stack's copper layers sits in the flex, as a fraction of the flex's
/// thickness `base` from its top: a layer of the rigid parts only gets a depth below 0 (above the
/// flex) or beyond 1 (below it), from the stack that has it.
fn flex_depths(stacks: &[&SubStack], thinnest: &SubStack, ids: &[Option<u8>], base: f64) -> HashMap<u8, f64> {
    let mut out = HashMap::new();
    let present = |s: &SubStack, k: usize| s.layers.get(k).copied().flatten();
    // The flex's own material: layers it has that have a thickness (paste and overlay have none).
    let flex: Vec<usize> = (0..thinnest.layers.len()).filter(|&k| present(thinnest, k).is_some_and(|(t, _)| t > 0.0)).collect();
    let (Some(&first), Some(&last)) = (flex.first(), flex.last()) else { return out };
    if !(base > 0.0) {
        return out;
    }
    for (j, id) in ids.iter().enumerate() {
        let Some(id) = id else { continue };
        let Some(stack) = std::iter::once(thinnest).chain(stacks.iter().copied()).find(|s| present(s, j).is_some()) else { continue };
        let own = present(stack, j).map_or(0.0, |(t, _)| t);
        let sum = |range: std::ops::Range<usize>, s: &SubStack| range.filter_map(|k| present(s, k)).map(|(t, _)| t).sum::<f64>();
        let depth = if present(thinnest, j).is_some() {
            sum(0..j, thinnest) + own / 2.0
        } else if j > last {
            base + sum(last + 1..j, stack) + own / 2.0
        } else if j < first {
            -(sum(j + 1..first, stack) + own / 2.0)
        } else {
            continue;
        };
        out.insert(*id, depth / base);
    }
    out
}

impl SubStack {
    fn thickness(&self) -> f64 {
        self.layers.iter().flatten().map(|(t, _)| t).sum()
    }
}

/// The board's sub-stacks from Board6's `V9_` stack: every stack layer, with the stacks that
/// leave it out (`…{stack id}CONTEXT=1`).
fn sub_stacks(p: &BTreeMap<String, String>) -> Vec<SubStack> {
    let mut stacks = Vec::new();
    for i in 0..64 {
        let Some(id) = p.get(&format!("V9_SUBSTACK{i}_ID")) else { break };
        stacks.push(SubStack { id: id.trim().to_ascii_uppercase(), layers: Vec::new() });
    }
    for j in 0..1024 {
        let prefix = format!("V9_STACK_LAYER{j}_");
        if !p.contains_key(&format!("{prefix}NAME")) {
            break;
        }
        let copper = p.get(&format!("{prefix}COPTHICK")).map(|v| unit_mm(Some(v)));
        let dielectric = p.get(&format!("{prefix}DIELHEIGHT")).map(|v| unit_mm(Some(v)));
        // Solder mask (dielectric type 3) is a coating, not part of the laminate.
        let mask = p.get(&format!("{prefix}DIELTYPE")).is_some_and(|t| t.trim() == "3");
        let thickness = if mask { 0.0 } else { copper.or(dielectric).unwrap_or(0.0).max(0.0) };
        for stack in &mut stacks {
            let left_out = p.get(&format!("{prefix}{{{}}}CONTEXT", stack.id.trim_matches(['{', '}']))).is_some_and(|v| v.trim() == "1");
            stack.layers.push((!left_out).then_some((thickness, copper.is_some())));
        }
    }
    stacks
}

/// A rigid-flex board: when its board regions use layer stacks of different thickness, the
/// board is built at the thinnest and each thicker region gets the difference as a stiffener, on
/// the side its extra layers are (below the last copper layer, or above the first). Every
/// region's bending lines fold the board.
fn rigid_flex(
    cfb: &Cfb<'_>,
    board_props: &BTreeMap<String, String>,
    names: &HashMap<u8, String>,
    board: &mut KicadBoard,
    warnings: &mut Vec<String>,
) {
    let stacks = sub_stacks(board_props);
    let mut regions = Vec::new();
    for (_, g) in simple_records(&cfb.read("BoardRegions/Data").unwrap_or_default()).into_iter().take(MAX_RECORDS) {
        if let Some(region) = read_region(&g) {
            regions.push(region);
        }
    }
    let stack_of = |region: &Region| -> Option<&SubStack> {
        let id = region.props.get("LAYERSTACKID")?.trim().to_ascii_uppercase();
        stacks.iter().find(|s| s.id == id)
    };
    // The thinnest stack a region uses is the board's own.
    let used: Vec<&SubStack> = regions.iter().filter_map(stack_of).collect();
    let base = used.iter().map(|s| s.thickness()).filter(|t| *t > 0.0).fold(f64::INFINITY, f64::min);
    let thick_regions = used.iter().any(|s| s.thickness() > base + 1e-6);
    if base.is_finite() && thick_regions {
        board.thickness = base;
        let thinnest = used.iter().copied().find(|s| (s.thickness() - base).abs() <= 1e-6);
        // The board's own faces are the flex's: masked only where its stack has a mask (a flex
        // has coverlay instead, part of its own thickness).
        if let (Some(mask), Some(thinnest)) = (board.mask.as_mut(), thinnest) {
            mask.faces = stack_masks(board_props, thinnest);
        }
        // The inner copper layers' depths, now in the flex: a rigid part's own layers lie
        // outside it.
        if let Some(thinnest) = thinnest {
            let count = thinnest.layers.len();
            let depths = flex_depths(&used, thinnest, &stack_copper_ids(board_props, count), base);
            for (layer, name) in names {
                let Some(n) = name.strip_prefix("In").and_then(|n| n.strip_suffix(".Cu")).and_then(|n| n.parse::<u32>().ok()) else { continue };
                let Some(depth) = depths.get(layer) else { continue };
                match board.inner_layers.iter_mut().find(|(m, _)| *m == n) {
                    Some(entry) => entry.1 = *depth,
                    None => board.inner_layers.push((n, *depth)),
                }
            }
        }
        let area = |ring: &[[f64; 2]]| {
            let n = ring.len();
            (0..n).map(|i| ring[i][0] * ring[(i + 1) % n][1] - ring[(i + 1) % n][0] * ring[i][1]).sum::<f64>().abs() * 0.5
        };
        for region in &regions {
            let (Some(stack), Some(thinnest), Some(outer)) = (stack_of(region), thinnest, region.rings.first()) else { continue };
            // A smaller region over this one (a board-wide default region under the others) has
            // its own stack there.
            let cut: Vec<Vec<[f64; 2]>> = regions
                .iter()
                .filter_map(|r| r.rings.first())
                .filter(|ring| !std::ptr::eq(*ring, outer) && area(ring) < area(outer))
                .cloned()
                .collect();
            let mut copper_extra = false;
            // The flex's own first copper layer: extra layers before it sit on top.
            let first_copper = thinnest.layers.iter().position(|l| l.is_some_and(|(_, c)| c)).unwrap_or(0);
            let (mut above, mut below) = (0.0, 0.0);
            for (j, layer) in stack.layers.iter().enumerate() {
                let in_flex = thinnest.layers.get(j).copied().flatten();
                let Some((t, _)) = layer else {
                    // The flex's own layer this stack leaves out (its coverlay, in a rigid part)
                    // is room the rigid part's layers on that side take up.
                    if let Some((t, _)) = in_flex {
                        if j < first_copper {
                            above -= t;
                        } else {
                            below -= t;
                        }
                    }
                    continue;
                };
                if in_flex.is_some() {
                    continue;
                }
                // Layers beyond the flex's own copper: below it, or above it.
                let copper = layer.is_some_and(|(_, c)| c);
                copper_extra |= copper;
                if j < first_copper {
                    above += t;
                } else {
                    below += t;
                }
            }
            let name = if copper_extra { "Rigid section" } else { "Stiffener" };
            for (thickness, below) in [(below, true), (above, false)] {
                if thickness > 1e-6 {
                    board.stiffeners.push(kicad_in::KicadStiffener {
                        name: name.into(),
                        carries: copper_extra,
                        outline: outer.clone(),
                        cut: cut.clone(),
                        thickness,
                        below,
                        masked: stack_masks(board_props, stack)[usize::from(below)],
                    });
                }
            }
        }
    }
    // Bending lines: `angle;radius;fold index;x1;y1;x2;y2`, the angle in degrees, the rest in
    // internal units and the ends from the region's lower left corner. A line crossing several
    // regions is stored in each: it is one bend.
    for region in &regions {
        let Some(outer) = region.rings.first() else { continue };
        let min_x = outer.iter().map(|p| p[0]).fold(f64::INFINITY, f64::min);
        let min_y = outer.iter().map(|p| p[1]).fold(f64::INFINITY, f64::min);
        let count = region.props.get("BENDINGLINECOUNT").and_then(|n| n.trim().parse::<usize>().ok()).unwrap_or(0).min(256);
        for k in 0..count {
            let Some(line) = region.props.get(&format!("BENDINGLINE{k}")) else { continue };
            let fields: Vec<f64> = line.split(';').map(|f| f.trim().parse::<f64>().unwrap_or(f64::NAN)).collect();
            // Newer files add fields after these seven.
            let [angle, radius, _, x1, y1, x2, y2, ..] = fields.as_slice() else {
                warnings.push(format!("a bending line could not be read: {line}"));
                continue;
            };
            let bend = kicad_in::KicadBend {
                a: [min_x + x1 * IU_MM, min_y + y1 * IU_MM],
                b: [min_x + x2 * IU_MM, min_y + y2 * IU_MM],
                angle: *angle,
                radius: radius * IU_MM,
            };
            let numbers = [bend.a[0], bend.a[1], bend.b[0], bend.b[1], bend.angle, bend.radius];
            if !numbers.iter().all(|v| v.is_finite()) || bend.angle.abs() < 1e-9 {
                continue;
            }
            match board.bends.iter_mut().find(|b| same_bend(b, &bend)) {
                Some(line) => join_bend(line, &bend),
                None => board.bends.push(bend),
            }
        }
    }
    if !board.bends.is_empty() {
        warnings.push(format!(
            "{} bending line(s): the board is folded on them, the side farthest from them kept still; each bend's fold order is not read",
            board.bends.len()
        ));
    }
}

/// Stretch `line` to cover `piece` too (both on one straight line).
fn join_bend(line: &mut kicad_in::KicadBend, piece: &kicad_in::KicadBend) {
    let d = [line.b[0] - line.a[0], line.b[1] - line.a[1]];
    let length2 = d[0] * d[0] + d[1] * d[1];
    if !(length2 > 1e-18) {
        return;
    }
    let t = |p: [f64; 2]| ((p[0] - line.a[0]) * d[0] + (p[1] - line.a[1]) * d[1]) / length2;
    let (lo, hi) = [t(piece.a), t(piece.b)].iter().fold((0.0f64, 1.0f64), |(lo, hi), &v| (lo.min(v), hi.max(v)));
    let a = line.a;
    line.a = [a[0] + d[0] * lo, a[1] + d[1] * lo];
    line.b = [a[0] + d[0] * hi, a[1] + d[1] * hi];
}

/// Two pieces of one bending line: the same angle and radius, on one straight line.
fn same_bend(a: &kicad_in::KicadBend, b: &kicad_in::KicadBend) -> bool {
    if (a.angle - b.angle).abs() > 1e-6 || (a.radius - b.radius).abs() > 1e-6 {
        return false;
    }
    let d = [a.b[0] - a.a[0], a.b[1] - a.a[1]];
    let length = d[0].det_hypot(d[1]);
    if !(length > 1e-9) {
        return false;
    }
    // Both ends of `b` within a micron of `a`'s line.
    let off = |p: [f64; 2]| ((p[0] - a.a[0]) * d[1] - (p[1] - a.a[1]) * d[0]).abs() / length;
    off(b.a) < 1e-3 && off(b.b) < 1e-3
}

// ---------------------------------------------------------------- layer stack

/// The copper layers from top to bottom, following Altium's `LAYER<n>NEXT` chain.
fn layer_stack(p: &BTreeMap<String, String>) -> Vec<u8> {
    let mut out = Vec::new();
    let mut layer = L_TOP;
    while layer != 0 && !out.contains(&layer) && (layer <= L_BOTTOM || (39..=54).contains(&layer)) && out.len() < 64 {
        out.push(layer);
        layer = p.get(&format!("LAYER{layer}NEXT")).and_then(|v| v.trim().parse::<u8>().ok()).unwrap_or(0);
    }
    if !out.contains(&L_BOTTOM) {
        out.push(L_BOTTOM);
    }
    out
}

/// A fill's rectangle from its corners `a`, `b` (mm, Altium's Y up) turned by `rot` degrees about
/// its centre, in the board file's frame (Y down).
fn fill_ring(a: [f64; 2], b: [f64; 2], rot: f64) -> Vec<[f64; 2]> {
    let (c, hw, hh) = ([(a[0] + b[0]) / 2.0, (a[1] + b[1]) / 2.0], (b[0] - a[0]).abs() / 2.0, (b[1] - a[1]).abs() / 2.0);
    let (s, k) = rot.to_radians().det_sin_cos();
    [[-hw, -hh], [hw, -hh], [hw, hh], [-hw, hh]].iter().map(|d| [c[0] + d[0] * k - d[1] * s, -(c[1] + d[0] * s + d[1] * k)]).collect()
}

/// The board's thickness (copper and dielectrics of the stack; 1.6 mm when the stack gives no
/// sensible value) and how deep each layer's copper sits, as a fraction of it.
fn stack_depths(p: &BTreeMap<String, String>, stack: &[u8]) -> (f64, HashMap<u8, f64>) {
    let mut depth = 0.0;
    let mut at = HashMap::new();
    for (k, layer) in stack.iter().enumerate() {
        let copper = p.get(&format!("LAYER{layer}COPTHICK")).map(|v| unit_mm(Some(v))).filter(|v| *v > 0.0).unwrap_or(0.035);
        at.insert(*layer, depth + copper / 2.0);
        depth += copper;
        if k + 1 < stack.len() {
            depth += unit_mm(p.get(&format!("LAYER{layer}DIELHEIGHT"))).max(0.0);
        }
    }
    if !(0.05..=20.0).contains(&depth) {
        let n = stack.len().max(2) as f64;
        let even: HashMap<u8, f64> = stack.iter().enumerate().map(|(k, l)| (*l, k as f64 / (n - 1.0))).collect();
        return (1.6, even);
    }
    (depth, at.into_iter().map(|(l, d)| (l, (d / depth).clamp(0.0, 1.0))).collect())
}

// ---------------------------------------------------------------- geometry

struct Vertex {
    x: f64,
    y: f64,
    arc: Option<([f64; 2], f64, f64, f64)>,
}

/// The `VX<n>`, `VY<n>` vertices of an outline or polygon record (mm, Y up), each with its arc
/// (`KIND<n>` 1: centre, radius, start and end angle in degrees) to the next vertex.
fn vertices(p: &BTreeMap<String, String>) -> Vec<Vertex> {
    let mut out = Vec::new();
    let mut k = 0usize;
    while let (Some(x), Some(y)) = (p.get(&format!("VX{k}")), p.get(&format!("VY{k}"))) {
        if out.len() >= MAX_VERTICES {
            break;
        }
        let arc = (p.get(&format!("KIND{k}")).map(String::as_str) == Some("1")).then(|| {
            (
                [unit_mm(p.get(&format!("CX{k}"))), unit_mm(p.get(&format!("CY{k}")))],
                unit_mm(p.get(&format!("R{k}"))),
                number(p.get(&format!("SA{k}"))),
                number(p.get(&format!("EA{k}"))),
            )
        });
        out.push(Vertex { x: unit_mm(Some(x)), y: unit_mm(Some(y)), arc });
        k += 1;
    }
    out
}

/// The board outline as Edge.Cuts strokes in the board file's frame (Y down): a line or an arc
/// from each vertex to the next, closed back to the first.
fn outline_strokes(vertices: &[Vertex]) -> Vec<KicadStroke> {
    let n = vertices.len();
    if n < 2 {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (k, v) in vertices.iter().enumerate() {
        let Some(next) = vertices.get((k + 1) % n) else { continue };
        let (a, b) = ([v.x, v.y], [next.x, next.y]);
        if (a[0] - b[0]).det_hypot(a[1] - b[1]) < 1e-6 {
            continue;
        }
        let flip = |p: [f64; 2]| [p[0], -p[1]];
        let circular = v.arc.and_then(|(c, r, sa, ea)| {
            if !(r > 0.0) {
                return None;
            }
            let mut sweep = (ea - sa).rem_euclid(360.0);
            if sweep < 1e-9 {
                sweep = 360.0;
            }
            let (s, k) = (sa + sweep / 2.0).to_radians().det_sin_cos();
            let mid = [c[0] + r * k, c[1] + r * s];
            Some(vec![flip(a), flip(mid), flip(b)])
        });
        out.push(KicadStroke { circular, layer: "Edge.Cuts".into(), points: vec![flip(a), flip(b)], closed: false, filled: false, width: 0.0 });
    }
    out
}

/// An arc's points (mm, Y up), anticlockwise from `start` to `end` degrees; a whole circle when
/// they are a full turn apart (or equal).
fn arc_points(center: [f64; 2], radius: f64, start: f64, end: f64) -> Option<Vec<[f64; 2]>> {
    if !(radius > 0.0 && radius.is_finite() && start.is_finite() && end.is_finite()) {
        return None;
    }
    let mut sweep = (end - start).rem_euclid(360.0);
    if sweep < 1e-9 {
        sweep = 360.0;
    }
    let step = 2.0 * (1.0 - ARC_TOLERANCE / radius).clamp(-1.0, 1.0).det_acos().to_degrees();
    let n = if step.is_finite() && step > 0.0 { (sweep / step).ceil() as usize } else { 8 };
    let n = n.clamp(2, 512);
    Some(
        (0..=n)
            .map(|i| {
                let (s, k) = (start + sweep * i as f64 / n as f64).to_radians().det_sin_cos();
                [center[0] + radius * k, center[1] + radius * s]
            })
            .collect(),
    )
}

struct Region {
    layer: u8,
    props: BTreeMap<String, String>,
    /// The outer ring, then the holes (mm, Y up).
    rings: Vec<Vec<[f64; 2]>>,
}

fn read_region(g: &[u8]) -> Option<Region> {
    let layer = *g.first()?;
    let holes = u16_at(g, 14)? as usize;
    let plen = u32_at(g, 18)? as usize;
    let props = props(g.get(22..22usize.checked_add(plen)?)?);
    let mut at = 22usize.checked_add(plen)?;
    let mut rings = Vec::new();
    for _ in 0..holes.checked_add(1)?.min(10_000) {
        let n = u32_at(g, at)? as usize;
        if n > MAX_VERTICES {
            return None;
        }
        let mut ring = Vec::with_capacity(n);
        for i in 0..n {
            let o = at + 4 + i * 16;
            ring.push([f64_at(g, o)? * IU_MM, f64_at(g, o + 8)? * IU_MM]);
        }
        at = at.checked_add(4 + n * 16)?;
        if ring.len() >= 3 && ring.iter().flatten().all(|v| v.is_finite()) {
            rings.push(ring);
        }
    }
    (!rings.is_empty()).then_some(Region { layer, props, rings })
}

// ---------------------------------------------------------------- records

/// The colour (`0x00BBGGRR`) Altium's footprint wizard gives the middle of every two-terminal chip,
/// whatever the part is.
const WIZARD_CHIP_COLOR: u32 = 0x00B5_C9CF;

/// The colour of a chip part's middle by what the part is, where its footprint only has the
/// wizard's (a capacitor's ceramic, which it keeps). `None` keeps the body's own colour: one a
/// designer chose, or a part of no known type. The designator says what the part is before the
/// footprint does: a fuse can sit on a resistor's footprint.
fn chip_color(color: u32, designator: &str, pattern: &str) -> Option<[f32; 3]> {
    if color & 0x00FF_FFFF != WIZARD_CHIP_COLOR {
        return None;
    }
    let letters = |text: &str| text.trim().chars().take_while(char::is_ascii_alphabetic).collect::<String>().to_ascii_uppercase();
    let of = |kind: &str| match kind {
        "C" | "CAP" => Some(None),
        // Black resistive film under its glaze.
        "R" | "RN" | "RS" | "RT" | "RV" | "RES" => Some(Some([0.09, 0.09, 0.10])),
        // Grey ferrite.
        "L" | "FB" | "IND" => Some(Some([0.36, 0.37, 0.40])),
        // The red-brown of a glass diode.
        "D" | "ZD" | "TVS" | "DIO" => Some(Some([0.45, 0.17, 0.10])),
        // White ceramic.
        "F" | "FUSE" => Some(Some([0.93, 0.93, 0.90])),
        _ => None,
    };
    of(&letters(designator)).or_else(|| of(&letters(pattern))).flatten()
}

/// An Altium colour (`0x00BBGGRR`) as RGB.
fn altium_color(c: u32) -> [f32; 3] {
    let channel = |shift: u32| ((c >> shift) & 0xFF) as f32 / 255.0;
    [channel(0), channel(8), channel(16)]
}

fn mm(v: i32) -> f64 {
    v as f64 * IU_MM
}

fn u16_at(d: &[u8], o: usize) -> Option<u16> {
    d.get(o..o.checked_add(2)?).and_then(|b| b.try_into().ok()).map(u16::from_le_bytes)
}

fn u32_at(d: &[u8], o: usize) -> Option<u32> {
    d.get(o..o.checked_add(4)?).and_then(|b| b.try_into().ok()).map(u32::from_le_bytes)
}

fn i32_at(d: &[u8], o: usize) -> Option<i32> {
    d.get(o..o.checked_add(4)?).and_then(|b| b.try_into().ok()).map(i32::from_le_bytes)
}

fn u64_at(d: &[u8], o: usize) -> Option<u64> {
    d.get(o..o.checked_add(8)?).and_then(|b| b.try_into().ok()).map(u64::from_le_bytes)
}

fn f64_at(d: &[u8], o: usize) -> Option<f64> {
    d.get(o..o.checked_add(8)?).and_then(|b| b.try_into().ok()).map(f64::from_le_bytes).filter(|v| v.is_finite())
}

/// `[type u8][length u32][payload]` records (Tracks6, Arcs6, Vias6, Fills6, Regions6, ...).
fn simple_records(d: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while let (Some(kind), Some(n)) = (d.get(i).copied(), u32_at(d, i + 1)) {
        let start = i + 5;
        let Some(payload) = start.checked_add(n as usize).and_then(|end| d.get(start..end)) else { break };
        out.push((kind, payload.to_vec()));
        i = start + n as usize;
        if out.len() > MAX_RECORDS {
            break;
        }
    }
    out
}

/// `[length u32][property text]` records (Board6, Components6, Polygons6, Models).
fn text_records(d: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while let Some(n) = u32_at(d, i) {
        let start = i + 4;
        let Some(payload) = start.checked_add(n as usize).and_then(|end| d.get(start..end)) else { break };
        out.push(payload.to_vec());
        i = start + n as usize;
        if out.len() > MAX_RECORDS {
            break;
        }
    }
    out
}

/// `[type u8]` then `nsub` × `[length u32][payload]` records (Pads6: 6, Texts6: 2).
fn multi_records(d: &[u8], nsub: usize) -> Vec<(u8, Vec<Vec<u8>>)> {
    let mut out = Vec::new();
    let mut i = 0usize;
    'records: while let Some(kind) = d.get(i).copied() {
        i += 1;
        let mut subs = Vec::with_capacity(nsub);
        for _ in 0..nsub {
            let Some(n) = u32_at(d, i) else { break 'records };
            let start = i + 4;
            let Some(payload) = start.checked_add(n as usize).and_then(|end| d.get(start..end)) else { break 'records };
            subs.push(payload.to_vec());
            i = start + n as usize;
        }
        out.push((kind, subs));
        if out.len() > MAX_RECORDS {
            break;
        }
    }
    out
}

/// `|KEY=VALUE|KEY=VALUE` properties (Latin-1), keys upper-cased.
fn props(raw: &[u8]) -> BTreeMap<String, String> {
    let text: String = raw.iter().take_while(|b| **b != 0).map(|b| *b as char).collect();
    let mut out = BTreeMap::new();
    for part in text.split('|') {
        if let Some((k, v)) = part.split_once('=') {
            out.insert(k.trim().to_ascii_uppercase(), v.trim().to_string());
        }
    }
    out
}

/// `[length u8][Latin-1 text]`.
fn pascal(b: &[u8]) -> String {
    let n = b.first().copied().unwrap_or(0) as usize;
    b.get(1..1 + n).unwrap_or_default().iter().map(|c| *c as char).collect()
}

/// WideStrings6: `[index u32][byte length u32][UTF-16LE text]`.
fn wide_strings(d: &[u8]) -> HashMap<u32, String> {
    let mut out = HashMap::new();
    let mut i = 0usize;
    while let (Some(index), Some(n)) = (u32_at(d, i), u32_at(d, i + 4)) {
        let start = i + 8;
        let Some(raw) = start.checked_add(n as usize).and_then(|end| d.get(start..end)) else { break };
        let units: Vec<u16> = raw.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c)).collect();
        out.insert(index, String::from_utf16_lossy(&units).trim_end_matches('\0').to_string());
        i = start + n as usize;
        if out.len() > MAX_RECORDS {
            break;
        }
    }
    out
}

/// A length such as `10780mil`, `2.5mm` or `0.1in` in millimetres (mil when no unit is given); 0
/// when missing or unreadable.
fn unit_mm(v: Option<&String>) -> f64 {
    let Some(v) = v else { return 0.0 };
    let v = v.trim();
    let lower = v.to_ascii_lowercase();
    let (number, scale) = if let Some(n) = lower.strip_suffix("mil") {
        (n, 0.0254)
    } else if let Some(n) = lower.strip_suffix("mm") {
        (n, 1.0)
    } else if let Some(n) = lower.strip_suffix("in") {
        (n, 25.4)
    } else {
        (lower.as_str(), 0.0254)
    };
    number.trim().parse::<f64>().ok().filter(|n| n.is_finite() && n.abs() < 1e9).map_or(0.0, |n| n * scale)
}

fn number(v: Option<&String>) -> f64 {
    v.and_then(|v| v.trim().parse::<f64>().ok()).filter(|n| n.is_finite()).unwrap_or(0.0)
}

// ---------------------------------------------------------------- compound file

const FREESECT: u32 = 0xFFFF_FFFF;
const ENDOFCHAIN: u32 = 0xFFFF_FFFE;
const CFB_MAGIC: [u8; 8] = [0xD0, 0xCF, 0x11, 0xE0, 0xA1, 0xB1, 0x1A, 0xE1];

/// A read-only Compound File Binary container ([MS-CFB]): its streams by path (`Board6/Data`).
struct Cfb<'a> {
    data: &'a [u8],
    sector: usize,
    mini: usize,
    cutoff: u64,
    fat: Vec<u32>,
    minifat: Vec<u32>,
    ministream: Vec<u8>,
    streams: HashMap<String, (u32, u64)>,
}

impl<'a> Cfb<'a> {
    fn open(data: &'a [u8]) -> Result<Self> {
        let bad = |what: &str| IoError::Invalid(format!("not an Altium PCB document ({what})"));
        if data.get(..8) != Some(&CFB_MAGIC[..]) {
            return Err(bad("not a compound file"));
        }
        let shift = u16_at(data, 0x1E).ok_or_else(|| bad("no header"))?;
        let mini_shift = u16_at(data, 0x20).ok_or_else(|| bad("no header"))?;
        if !(shift == 9 || shift == 12) || mini_shift != 6 {
            return Err(bad("unsupported sector size"));
        }
        let sector = 1usize << shift;
        let mini = 1usize << mini_shift;
        let first_dir = u32_at(data, 0x30).ok_or_else(|| bad("no header"))?;
        let cutoff = u32_at(data, 0x38).ok_or_else(|| bad("no header"))? as u64;
        let first_minifat = u32_at(data, 0x3C).ok_or_else(|| bad("no header"))?;
        let mut difat_next = u32_at(data, 0x44).ok_or_else(|| bad("no header"))?;
        let per = sector / 4;
        let max_sectors = data.len() / sector + 1;
        let mut difat: Vec<u32> = (0..109).filter_map(|i| u32_at(data, 0x4C + i * 4)).collect();
        let mut guard = 0usize;
        while difat_next != FREESECT && difat_next != ENDOFCHAIN && guard < max_sectors {
            let o = (difat_next as usize + 1) * sector;
            let values: Vec<u32> = (0..per).filter_map(|i| u32_at(data, o + i * 4)).collect();
            if values.len() != per {
                break;
            }
            difat.extend_from_slice(values.get(..per - 1).unwrap_or_default());
            difat_next = values.last().copied().unwrap_or(ENDOFCHAIN);
            guard += 1;
        }
        let mut fat = Vec::new();
        for s in difat.into_iter().filter(|s| *s != FREESECT && *s != ENDOFCHAIN).take(max_sectors) {
            let o = (s as usize + 1) * sector;
            fat.extend((0..per).filter_map(|i| u32_at(data, o + i * 4)));
        }
        let mut cfb = Cfb { data, sector, mini, cutoff, fat, minifat: Vec::new(), ministream: Vec::new(), streams: HashMap::new() };
        let dir = cfb.chain(first_dir, u64::MAX);
        let entries: Vec<&[u8]> = dir.as_chunks::<128>().0.iter().map(|c| &c[..]).collect();
        let root = entries.first().ok_or_else(|| bad("no directory"))?;
        let (root_start, root_size) = (u32_at(root, 116).unwrap_or(ENDOFCHAIN), u64_at(root, 120).unwrap_or(0));
        cfb.ministream = cfb.chain(root_start, root_size);
        if first_minifat != FREESECT && first_minifat != ENDOFCHAIN {
            let raw = cfb.chain(first_minifat, u64::MAX);
            cfb.minifat = raw.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)).collect();
        }
        // Walk the red-black trees of the storages: every stream by its path.
        let mut stack: Vec<(u32, String)> = vec![(u32_at(root, 76).unwrap_or(FREESECT), String::new())];
        let mut visited = 0usize;
        while let Some((index, prefix)) = stack.pop() {
            visited += 1;
            if visited > entries.len().saturating_mul(2) + 8 {
                break;
            }
            let Some(e) = entries.get(index as usize) else { continue };
            let len = (u16_at(e, 64).unwrap_or(0) as usize).saturating_sub(2).min(64);
            let units: Vec<u16> = e.get(..len).unwrap_or_default().as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c)).collect();
            let name = String::from_utf16_lossy(&units);
            let path = format!("{prefix}{name}");
            for side in [u32_at(e, 68), u32_at(e, 72)].into_iter().flatten() {
                if side != FREESECT {
                    stack.push((side, prefix.clone()));
                }
            }
            match e.get(66) {
                Some(1) => {
                    if let Some(child) = u32_at(e, 76).filter(|c| *c != FREESECT) {
                        stack.push((child, format!("{path}/")));
                    }
                }
                Some(2) => {
                    let mut size = u64_at(e, 120).unwrap_or(0);
                    if cfb.sector == 512 {
                        size &= 0xFFFF_FFFF;
                    }
                    cfb.streams.insert(path, (u32_at(e, 116).unwrap_or(ENDOFCHAIN), size));
                }
                _ => {}
            }
        }
        Ok(cfb)
    }

    /// A sector chain's bytes, at most `limit` of them.
    fn chain(&self, start: u32, limit: u64) -> Vec<u8> {
        let mut out = Vec::new();
        let mut s = start;
        let mut guard = 0usize;
        while s != FREESECT && s != ENDOFCHAIN && guard <= self.fat.len() && (out.len() as u64) < limit {
            let o = (s as usize).saturating_add(1).saturating_mul(self.sector);
            let Some(bytes) = self.data.get(o..o.saturating_add(self.sector)) else { break };
            out.extend_from_slice(bytes);
            s = self.fat.get(s as usize).copied().unwrap_or(ENDOFCHAIN);
            guard += 1;
        }
        if (out.len() as u64) > limit {
            out.truncate(limit as usize);
        }
        out
    }

    fn mini_chain(&self, start: u32, limit: u64) -> Vec<u8> {
        let mut out = Vec::new();
        let mut s = start;
        let mut guard = 0usize;
        while s != FREESECT && s != ENDOFCHAIN && guard <= self.minifat.len() && (out.len() as u64) < limit {
            let o = (s as usize).saturating_mul(self.mini);
            let Some(bytes) = self.ministream.get(o..o.saturating_add(self.mini)) else { break };
            out.extend_from_slice(bytes);
            s = self.minifat.get(s as usize).copied().unwrap_or(ENDOFCHAIN);
            guard += 1;
        }
        if (out.len() as u64) > limit {
            out.truncate(limit as usize);
        }
        out
    }

    /// A stream's bytes, or `None` when the container has no such stream.
    fn read(&self, path: &str) -> Option<Vec<u8>> {
        let (start, size) = *self.streams.get(path)?;
        if size > self.data.len() as u64 {
            return None;
        }
        Some(if size < self.cutoff { self.mini_chain(start, size) } else { self.chain(start, size) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Altium's footprint wizard colours every chip alike: the middle is told apart by what the part
    /// is (its designator, then its footprint), and a colour someone chose is kept.
    /// A pad whose mask margin takes in all of it (Altium's covered pads: -2.54 m) has no opening,
    /// a custom shape's outline included; a small negative margin still opens.
    #[test]
    fn a_pad_covered_by_its_mask_margin_has_no_opening() {
        let source = "(kicad_pcb (footprint \"R\" (at 10 5) (pad \"1\" smd rect (at 0 0) (size 1 0.5) (layers \"F.Cu\" \"F.Mask\"))))";
        let board = kicad_in::parse_kicad_board(source.as_bytes(), "mask.kicad_pcb").unwrap();
        let pad = board.footprints[0].pads[0].clone();
        let custom = vec![vec![[0.0, 0.0], [1.0, 0.0], [1.0, 0.4], [0.0, 0.4]]];
        for (margin, custom, closed) in [
            (-2539.97, Vec::new(), true),
            (-2539.97, custom.clone(), true),
            (-0.25, Vec::new(), true),
            (-0.05, Vec::new(), false),
            (-0.05, custom, false),
            (0.0, Vec::new(), false),
        ] {
            let pad = KicadPad { solder_mask_margin: Some(margin), custom, ..pad.clone() };
            assert_eq!(mask_closed(&pad), closed, "{margin} {:?}", pad.custom);
        }
    }

    #[test]
    fn chips_are_coloured_by_what_they_are() {
        let of = |designator: &str, pattern: &str| chip_color(WIZARD_CHIP_COLOR, designator, pattern);
        let capacitor = altium_color(WIZARD_CHIP_COLOR);
        let kinds = [
            of("C12", "CAP_0402").unwrap_or(capacitor),
            of("R1_A", "RES_0402").unwrap_or(capacitor),
            of("L3", "IND_0402").unwrap_or(capacitor),
            of("D4", "D_0402").unwrap_or(capacitor),
            of("F1", "RES_1206").unwrap_or(capacitor),
        ];
        for (i, a) in kinds.iter().enumerate() {
            assert!(kinds.iter().skip(i + 1).all(|b| a != b), "{kinds:?}");
        }
        assert_eq!(kinds[0], capacitor);
        assert_eq!(of("FB2", "IND_0201"), of("L3", "IND_0402"));
        assert_eq!(of("", "RES_0402"), of("R1", ""), "the footprint says it where the designator does not");
        assert_eq!(of("U7", "X_1612"), None);
        assert_eq!(chip_color(0x00C0_C0C0, "R1", "RES_0402"), None, "its ends stay metal");
    }

    #[test]
    fn lengths_read_in_their_units() {
        assert!((unit_mm(Some(&"100mil".to_string())) - 2.54).abs() < 1e-12);
        assert!((unit_mm(Some(&"2.5mm".to_string())) - 2.5).abs() < 1e-12);
        assert!((unit_mm(Some(&"10".to_string())) - 0.254).abs() < 1e-12);
        assert_eq!(unit_mm(Some(&"x".to_string())), 0.0);
    }

    #[test]
    fn hostile_bytes_are_refused_not_panicking() {
        for data in [&b""[..], &b"garbage"[..], &CFB_MAGIC[..], &[0xD0u8; 600][..]] {
            assert!(parse_altium_board(data, "x.PcbDoc", &KicadOptions::default()).is_err());
        }
        let mut header = vec![0u8; 4096];
        header[..8].copy_from_slice(&CFB_MAGIC);
        header[0x1E] = 9;
        header[0x20] = 6;
        assert!(parse_altium_board(&header, "x.PcbDoc", &KicadOptions::default()).is_err());
    }

    #[test]
    fn records_stop_at_truncated_lengths() {
        assert!(simple_records(&[4, 255, 255, 255, 255, 1]).is_empty());
        assert!(text_records(&[200, 0, 0, 0, b'a']).is_empty());
        assert_eq!(props(b"|A=1|b= x |\0junk").get("B").map(String::as_str), Some("x"));
    }

    #[test]
    fn a_flex_whose_only_copper_is_an_inner_layer_has_it_as_its_outer_copper() {
        // A flex of a coverlay, one inner copper layer (3) and a core; the rigid parts' outer
        // layers and their other inner one are left out.
        let ids = [Some(1), None, Some(3), None, Some(2), None, Some(32)];
        let flex = SubStack { id: "F".into(), layers: vec![None, Some((0.03, false)), Some((0.02, true)), Some((0.05, false)), None, None, None] };
        assert_eq!(outer_copper(&flex, &ids), [Some(3), Some(3)]);
        // A flex with the board's own outer layers has none of its own.
        let two = SubStack { id: "T".into(), layers: vec![Some((0.035, true)), None, None, Some((0.1, false)), None, None, Some((0.035, true))] };
        assert_eq!(outer_copper(&two, &ids), [None, None]);
        // A fill turned a quarter turn about its centre, in the pads' frame (Y down).
        let ring = fill_ring([0.0, 0.0], [4.0, 2.0], 90.0);
        let near = |p: [f64; 2], q: [f64; 2]| (p[0] - q[0]).abs() < 1e-9 && (p[1] - q[1]).abs() < 1e-9;
        assert!(near(ring[0], [3.0, 1.0]) && near(ring[2], [1.0, -3.0]), "{ring:?}");
        assert!(kicad_in::point_in_polygon(cad_values::Vec2::new(2.0, -1.0), &ring));
        assert!(!kicad_in::point_in_polygon(cad_values::Vec2::new(0.5, -1.0), &ring));
    }

    #[test]
    fn layers_take_altiums_own_names_or_its_defaults() {
        let mut p = BTreeMap::new();
        p.insert("LAYER1NAME".to_string(), "Signal A".to_string());
        p.insert("LAYER3NAME".to_string(), "Signal B".to_string());
        p.insert("LAYER33NAME".to_string(), " ".to_string());
        let copper: HashMap<u8, String> = [(L_TOP, "F.Cu"), (3, "In1.Cu"), (L_BOTTOM, "B.Cu")].into_iter().map(|(l, n)| (l, n.to_string())).collect();
        let names = source_layer_names(&p, &copper);
        let get = |board: &str| names.iter().find(|(n, _)| n == board).map(|(_, source)| source.as_str());
        assert_eq!(get("F.Cu"), Some("Signal A"));
        assert_eq!(get("In1.Cu"), Some("Signal B"));
        assert_eq!(get("B.Cu"), Some("Bottom Layer"));
        assert_eq!(get("F.SilkS"), Some("Top Overlay"), "a blank name keeps the default");
        assert_eq!(get("B.Mask"), Some("Bottom Solder"));
    }

    #[test]
    fn a_stack_has_mask_on_the_faces_whose_mask_layers_it_keeps() {
        // Top solder, top copper, core, bottom copper, bottom solder; the flex keeps only the
        // core and its copper (its coverlay is no mask).
        let mut p = BTreeMap::new();
        for (j, key, value) in
            [(0, "DIELTYPE", "3"), (1, "COPTHICK", "1.4mil"), (2, "DIELTYPE", "1"), (3, "COPTHICK", "1.4mil"), (4, "DIELTYPE", "3")]
        {
            p.insert(format!("V9_STACK_LAYER{j}_{key}"), value.to_string());
        }
        let layers = |keep: [bool; 5]| SubStack { id: "S".into(), layers: keep.iter().map(|k| k.then_some((0.0, false))).collect() };
        assert_eq!(stack_masks(&p, &layers([true; 5])), [true, true]);
        assert_eq!(stack_masks(&p, &layers([false, true, true, true, false])), [false, false]);
        assert_eq!(stack_masks(&p, &layers([true, true, true, true, false])), [true, false]);
    }

    #[test]
    fn a_rigid_parts_own_copper_lies_outside_the_flex() {
        // Flex: copper (layer 3) and a 2 mil core; the rigid part adds a core and copper (layer 2)
        // under it.
        let p = props(
            b"|V9_SUBSTACK0_ID={FLEX}|V9_SUBSTACK1_ID={RIGID}\
              |V9_STACK_LAYER0_NAME=Layer 1|V9_STACK_LAYER0_COPTHICK=1mil|V9_STACK_LAYER0_LAYERID=16777219\
              |V9_STACK_LAYER1_NAME=Core|V9_STACK_LAYER1_DIELHEIGHT=2mil\
              |V9_STACK_LAYER2_NAME=Rigid core|V9_STACK_LAYER2_DIELHEIGHT=10mil|V9_STACK_LAYER2_{FLEX}CONTEXT=1\
              |V9_STACK_LAYER3_NAME=Layer 2|V9_STACK_LAYER3_COPTHICK=1mil|V9_STACK_LAYER3_LAYERID=16777218|V9_STACK_LAYER3_{FLEX}CONTEXT=1\
              |V9_STACK_LAYER4_NAME=Bottom Paste",
        );
        let stacks = sub_stacks(&p);
        // The paste layer, in every stack with no thickness, does not make the flex reach down.
        let ids = stack_copper_ids(&p, 5);
        assert_eq!(ids, vec![Some(3), None, None, Some(2), None]);
        let base = stacks[0].thickness();
        let used: Vec<&SubStack> = stacks.iter().collect();
        let depths = flex_depths(&used, &stacks[0], &ids, base);
        // Layer 3 in the flex's top; layer 2 one rigid core below the flex's bottom.
        assert!((depths[&3] - 0.5 / 3.0).abs() < 1e-9, "{depths:?}");
        assert!((depths[&2] - (3.0 + 10.0 + 0.5) / 3.0).abs() < 1e-9, "{depths:?}");
    }

    #[test]
    fn sub_stacks_leave_out_their_context_layers_and_bend_pieces_merge() {
        let p = props(
            b"|V9_SUBSTACK0_ID={AA}|V9_SUBSTACK1_ID={BB}\
              |V9_STACK_LAYER0_NAME=Top|V9_STACK_LAYER0_COPTHICK=1.4mil\
              |V9_STACK_LAYER1_NAME=Core|V9_STACK_LAYER1_DIELHEIGHT=2mil\
              |V9_STACK_LAYER2_NAME=Bottom|V9_STACK_LAYER2_COPTHICK=1.4mil\
              |V9_STACK_LAYER3_NAME=Stiffener|V9_STACK_LAYER3_DIELHEIGHT=0.2mm|V9_STACK_LAYER3_{AA}CONTEXT=1\
              |V9_STACK_LAYER4_NAME=Mask|V9_STACK_LAYER4_DIELTYPE=3|V9_STACK_LAYER4_DIELHEIGHT=0.4mil",
        );
        let stacks = sub_stacks(&p);
        assert_eq!(stacks.len(), 2);
        let flex = 0.0254 * 4.8;
        assert!((stacks[0].thickness() - flex).abs() < 1e-9, "{}", stacks[0].thickness());
        assert!((stacks[1].thickness() - flex - 0.2).abs() < 1e-9, "{}", stacks[1].thickness());
        let bend = |a: [f64; 2], b: [f64; 2]| kicad_in::KicadBend { a, b, angle: 90.0, radius: 2.4 };
        assert!(same_bend(&bend([30.0, 19.0], [30.0, 32.8]), &bend([30.0, 79.0], [30.0, 65.2])));
        assert!(!same_bend(&bend([30.0, 19.0], [30.0, 32.8]), &bend([31.0, 19.0], [31.0, 32.8])));
        // Pieces join into the whole line.
        let mut line = bend([30.0, 19.0], [30.0, 32.8]);
        join_bend(&mut line, &bend([30.0, 79.0], [30.0, 65.2]));
        assert_eq!((line.a, line.b), ([30.0, 19.0], [30.0, 79.0]));
    }

    #[test]
    fn arcs_run_anticlockwise_and_close_full_circles() {
        let quarter = arc_points([0.0, 0.0], 1.0, 0.0, 90.0).unwrap_or_default();
        let (first, last) = (quarter.first().copied().unwrap_or_default(), quarter.last().copied().unwrap_or_default());
        assert!((first[0] - 1.0).abs() < 1e-9 && first[1].abs() < 1e-9);
        assert!(last[0].abs() < 1e-9 && (last[1] - 1.0).abs() < 1e-9);
        let full = arc_points([0.0, 0.0], 2.0, 30.0, 30.0).unwrap_or_default();
        let (a, b) = (full.first().copied().unwrap_or_default(), full.last().copied().unwrap_or_default());
        assert!((a[0] - b[0]).abs() < 1e-9 && (a[1] - b[1]).abs() < 1e-9 && full.len() > 8);
    }
}
