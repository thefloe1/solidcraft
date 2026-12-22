//! A flat sheet folded along straight bend lines: a flexible circuit's bending lines, or any thin
//! part laid flat in the plane `z = mid` and bent up or down about lines in that plane.
//!
//! Each bend is a straight line of the flat, a signed angle (positive turns the far side towards
//! `+z`) and the radius of the sheet's neutral surface (the depth `mid`, kept at its length). The
//! bend's zone is the band of the flat, centred on the line, whose width is that length
//! (`|angle| · radius`): it wraps onto the cylinder, and the flat beyond it turns rigidly with the
//! zone's far edge. One point of the flat, the root, stays where it is; each bend's far side is
//! the side away from the root. Bends are composed from the root outwards: a bend nearer the
//! root carries every bend beyond it rigidly.
//!
//! [`SheetFold::new`] takes each bend as its whole straight line, so every point on its far side
//! moves. [`SheetFold::on_sheet`] instead takes each bend as a segment across a sheet given by its
//! outline: the segments split the sheet into pieces, the largest piece stays, and a bend moves
//! only the pieces beyond it (and its own strip), so a flexible tail folds while the rigid frame
//! beside it stays. Bends whose segments cross, or that close a loop of pieces, are refused there.
//!
//! Points are plain `[f64; 3]`; a motion is a 3×4 affine map, rows applied to `[x, y, z, 1]`.

use crate::det::DetMath;

/// A straight bend of the flat: a line through `origin` along `direction`, the signed `angle` in
/// radians (positive towards `+z`) and the neutral surface's `radius`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SheetBend {
    /// A point of the line, in the flat.
    pub origin: [f64; 2],
    /// The line's direction (any length but zero).
    pub direction: [f64; 2],
    /// The turn, in radians: positive towards `+z`.
    pub angle: f64,
    /// The neutral surface's radius in the bend.
    pub radius: f64,
}

/// A 3×4 affine map: `p' = rows · [p, 1]`.
pub type Motion = [[f64; 4]; 3];

/// The identity motion.
pub const IDENTITY: Motion = [
    [1.0, 0.0, 0.0, 0.0],
    [0.0, 1.0, 0.0, 0.0],
    [0.0, 0.0, 1.0, 0.0],
];

/// A bend in its own frame: `along` the line, `across` (unit, pointing away from the root), the
/// sense `k` (±1), the angle's size, the radius and the zone's half width.
#[derive(Clone, Debug)]
struct Prepared {
    origin: [f64; 2],
    along: [f64; 2],
    across: [f64; 2],
    k: f64,
    angle: f64,
    radius: f64,
    half: f64,
    /// How far the root lies from the line (with a sheet: the depth of its near piece): bends
    /// nearer the root act last.
    root_distance: f64,
    /// With a sheet: the segment's span along the line, its near piece and the pieces beyond it.
    extent: f64,
    near: u32,
    far: Vec<bool>,
    /// With a sheet: the cells that bend with it, the zone's band reached from the segment
    /// through the sheet (a wide end reaching into the zone curls with the strip; a part of the
    /// sheet beside it that joins the strip only outside the zone does not).
    zone: Vec<bool>,
}

impl Prepared {
    /// `bend` ready to fold, its far side away from `root`. `Err` for a bad number, `Ok(None)`
    /// for a bend of no angle.
    #[allow(clippy::neg_cmp_op_on_partial_ord)] // `!(r > 0)`: a NaN is refused too
    fn new(bend: &SheetBend, root: [f64; 2]) -> Result<Option<Prepared>, ()> {
        let numbers = [
            bend.origin[0],
            bend.origin[1],
            bend.direction[0],
            bend.direction[1],
            bend.angle,
            bend.radius,
        ];
        if !numbers.iter().all(|v| v.is_finite())
            || !(bend.radius > 0.0)
            || bend.angle.abs() > std::f64::consts::TAU
        {
            return Err(());
        }
        if bend.angle == 0.0 {
            return Ok(None);
        }
        let length = bend.direction[0].det_hypot(bend.direction[1]);
        if !(length > 1e-12) {
            return Err(());
        }
        let along = [bend.direction[0] / length, bend.direction[1] / length];
        let mut across = [-along[1], along[0]];
        let side = (root[0] - bend.origin[0]) * across[0] + (root[1] - bend.origin[1]) * across[1];
        if side > 0.0 {
            across = [-across[0], -across[1]];
        }
        let angle = bend.angle.abs();
        Ok(Some(Prepared {
            origin: bend.origin,
            along,
            across,
            k: bend.angle.signum(),
            angle,
            radius: bend.radius,
            half: 0.5 * angle * bend.radius,
            root_distance: side.abs(),
            extent: length,
            near: NO_PIECE,
            far: Vec::new(),
            zone: Vec::new(),
        }))
    }

    /// Where `p` lies across the bend (positive: away from the root).
    fn across_of(&self, p: [f64; 2]) -> f64 {
        (p[0] - self.origin[0]) * self.across[0] + (p[1] - self.origin[1]) * self.across[1]
    }

    /// The bend's motion for the flat at `s` across it with its zone drawn as `stations` equal
    /// chords: inside the zone, `s` between two stations goes onto the chord between their images
    /// (at its own depth), so every surface of the sheet folds onto the same facets and a layer
    /// under a face stays under it. No stations: the exact cylinder, [`Self::motion`].
    fn chord_motion(&self, s: f64, mid: f64, stations: usize) -> Motion {
        if stations == 0 || !(s > -self.half && s < self.half) {
            return self.motion(s, mid);
        }
        let step = 2.0 * self.half / stations as f64;
        let i = (((s + self.half) / step).floor() as usize).min(stations - 1);
        let s0 = -self.half + step * i as f64;
        let s1 = s0 + step;
        let t = ((s - s0) / step).clamp(0.0, 1.0);
        // The motion of station `at`, taking the point first across to that station.
        let at_station = |at: f64| -> Motion {
            let m = self.motion(at, mid);
            let shift = [-(s - at) * self.across[0], -(s - at) * self.across[1]];
            let mut out = m;
            for (cells, row) in out.iter_mut().zip(m.iter()) {
                cells[3] += row[0] * shift[0] + row[1] * shift[1];
            }
            out
        };
        let (a, b) = (at_station(s0), at_station(s1));
        let mut out = a;
        for ((cells, ra), rb) in out.iter_mut().zip(a.iter()).zip(b.iter()) {
            for ((cell, x), y) in cells.iter_mut().zip(ra).zip(rb) {
                *cell = (1.0 - t) * x + t * y;
            }
        }
        out
    }

    /// The bend's motion for the flat at `s` across it: the identity before its zone, the zone's
    /// tangent frame there inside it, and the rigid turn of its far side beyond.
    fn motion(&self, s: f64, mid: f64) -> Motion {
        if s <= -self.half {
            return IDENTITY;
        }
        let width = 2.0 * self.half;
        let phi = self.angle * ((s + self.half) / width).clamp(0.0, 1.0);
        let (sin, cos) = phi.det_sin_cos();
        // In the bend's (across, z) plane: the image of the neutral point at `s`, its tangent and
        // its normal.
        let base = if s >= self.half {
            let end = [
                -self.half + self.radius * sin,
                self.k * self.radius * (1.0 - cos),
            ];
            [
                end[0] + (s - self.half) * cos,
                end[1] + (s - self.half) * self.k * sin,
            ]
        } else {
            [
                -self.half + self.radius * sin,
                self.k * self.radius * (1.0 - cos),
            ]
        };
        let tangent = [cos, self.k * sin];
        let normal = [-self.k * sin, cos];
        // p' = origin + across·(base_s + (s_p - s)·tangent_s + z'·normal_s) + along·u
        //      + ez·(mid + base_z + (s_p - s)·tangent_z + z'·normal_z), with s_p, u and z' affine in p.
        let [ax, ay] = self.across;
        let [lx, ly] = self.along;
        let [ox, oy] = self.origin;
        // s_p = ax·x + ay·y - (ax·ox + ay·oy); u = lx·x + ly·y - (lx·ox + ly·oy); z' = z - mid.
        let s0 = ax * ox + ay * oy;
        let u0 = lx * ox + ly * oy;
        // Image coordinates: c_s = base_s - s·t_s + t_s·s_p + n_s·z'; c_z likewise; c_u = u.
        let cs_const = base[0] - s * tangent[0] - tangent[0] * s0 - normal[0] * mid;
        let cz_const = base[1] - s * tangent[1] - tangent[1] * s0 - normal[1] * mid;
        let cs = [tangent[0] * ax, tangent[0] * ay, normal[0], cs_const];
        let cz = [tangent[1] * ax, tangent[1] * ay, normal[1], cz_const];
        let cu = [lx, ly, 0.0, -u0];
        let row = |a: f64, l: f64, o: f64| -> [f64; 4] {
            [
                a * cs[0] + l * cu[0],
                a * cs[1] + l * cu[1],
                a * cs[2] + l * cu[2],
                o + a * cs[3] + l * cu[3],
            ]
        };
        [
            row(ax, lx, ox),
            row(ay, ly, oy),
            [cz[0], cz[1], cz[2], mid + cz[3]],
        ]
    }
}

/// The bends of one sheet, ready to fold its points.
#[derive(Clone, Debug)]
pub struct SheetFold {
    bends: Vec<Prepared>,
    mid: f64,
    pieces: Option<Pieces>,
}

impl SheetFold {
    /// The fold of the sheet at depth `mid` by `bends`, `root` the point that stays. `None` for a
    /// number not finite, a direction of no length, a radius not above 0 or an angle beyond a
    /// whole turn; a bend of no angle is left out.
    pub fn new(bends: &[SheetBend], root: [f64; 2], mid: f64) -> Option<SheetFold> {
        if !(root.iter().all(|v| v.is_finite()) && mid.is_finite()) {
            return None;
        }
        let mut prepared = Vec::with_capacity(bends.len());
        for bend in bends {
            if let Some(p) = Prepared::new(bend, root).ok()? {
                prepared.push(p);
            }
        }
        prepared.sort_by(|a, b| a.root_distance.total_cmp(&b.root_distance));
        Some(SheetFold {
            bends: prepared,
            mid,
            pieces: None,
        })
    }

    /// The fold of a sheet bounded by `outline` (closed loops, inside by the even-odd rule: holes
    /// and cutouts are loops too) at depth `mid`, each bend a segment from its `origin` to
    /// `origin + direction` across the sheet. The segments split the sheet into pieces; the
    /// largest stays, and each bend moves the pieces beyond it. `None` for a bad number, an
    /// outline of no area, a segment that does not split the sheet, or segments that cross or
    /// close a loop of pieces.
    pub fn on_sheet(bends: &[SheetBend], outline: &[Vec<[f64; 2]>], mid: f64) -> Option<SheetFold> {
        if !mid.is_finite() {
            return None;
        }
        let first = *outline.iter().flatten().next()?;
        let mut prepared = Vec::with_capacity(bends.len());
        for bend in bends {
            if let Some(p) = Prepared::new(bend, first).ok()? {
                prepared.push(p);
            }
        }
        let segments: Vec<([f64; 2], [f64; 2])> = prepared
            .iter()
            .map(|b| {
                let end = [
                    b.origin[0] + b.along[0] * b.extent,
                    b.origin[1] + b.along[1] * b.extent,
                ];
                (b.origin, end)
            })
            .collect();
        let (pieces, sizes) = Pieces::build(outline, &segments)?;
        // Each bend joins the piece on its one side to the piece on its other.
        let mut joins = Vec::with_capacity(prepared.len());
        for bend in &prepared {
            let offset = 2.5 * pieces.cell;
            let mut sides = [NO_PIECE; 2];
            for (side, sign) in sides.iter_mut().zip([1.0, -1.0]) {
                for t in [0.5, 0.25, 0.75] {
                    let u = bend.extent * t;
                    let at = [
                        bend.origin[0] + bend.along[0] * u + sign * bend.across[0] * offset,
                        bend.origin[1] + bend.along[1] * u + sign * bend.across[1] * offset,
                    ];
                    if let Some(label) = pieces.label_at(at, 0) {
                        *side = label;
                        break;
                    }
                }
            }
            if sides.contains(&NO_PIECE) || sides[0] == sides[1] {
                return None;
            }
            joins.push(sides);
        }
        // From the largest piece outwards: each bend's near piece is the one reached first.
        let root = sizes
            .iter()
            .enumerate()
            .max_by_key(|&(i, size)| (*size, std::cmp::Reverse(i)))
            .map(|(i, _)| i)?;
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; sizes.len()];
        let mut depth = vec![usize::MAX; sizes.len()];
        *depth.get_mut(root)? = 0;
        let mut used = vec![false; prepared.len()];
        let mut queue = std::collections::VecDeque::from([root]);
        while let Some(piece) = queue.pop_front() {
            let here = *depth.get(piece)?;
            for (i, sides) in joins.iter().enumerate() {
                if used.get(i).copied().unwrap_or(true) {
                    continue;
                }
                let other = if sides[0] as usize == piece {
                    sides[1]
                } else if sides[1] as usize == piece {
                    sides[0]
                } else {
                    continue;
                };
                let other = other as usize;
                let reached = depth.get_mut(other)?;
                if *reached != usize::MAX {
                    // Two ways to one piece: a loop the fold cannot follow.
                    return None;
                }
                *reached = here + 1;
                *used.get_mut(i)? = true;
                *parent.get_mut(other)? = Some((piece, i));
                queue.push_back(other);
                let bend = prepared.get_mut(i)?;
                bend.near = piece as u32;
                bend.root_distance = here as f64;
                // `across` points into the far piece (sides[0] lies on +across).
                if sides[1] as usize == other {
                    bend.across = [-bend.across[0], -bend.across[1]];
                }
            }
        }
        if used.contains(&false) {
            return None;
        }
        for bend in &mut prepared {
            bend.far = vec![false; sizes.len()];
        }
        for piece in 0..sizes.len() {
            let mut at = piece;
            let mut guard = 0;
            while let Some((up, bend)) = parent.get(at).copied().flatten() {
                *prepared.get_mut(bend)?.far.get_mut(piece)? = true;
                at = up;
                guard += 1;
                if guard > sizes.len() {
                    return None;
                }
            }
        }
        for bend in &mut prepared {
            bend.zone = pieces.zone(bend);
        }
        prepared.sort_by(|a, b| a.root_distance.total_cmp(&b.root_distance));
        Some(SheetFold {
            bends: prepared,
            mid,
            pieces: Some(pieces),
        })
    }

    /// No bend to make.
    pub fn is_empty(&self) -> bool {
        self.bends.is_empty()
    }

    /// The rigid motion that carries the flat's neighbourhood of `p` (its tangent frame inside a
    /// bend's zone).
    pub fn motion(&self, p: [f64; 2]) -> Motion {
        self.motion_with(p, &[])
    }

    /// [`Self::motion`] with each bend's zone drawn as `stations[i]` chords (bend `i` in the
    /// fold's order; a bend not listed, or 0, follows its cylinder exactly).
    fn motion_with(&self, p: [f64; 2], stations: &[usize]) -> Motion {
        let mut out = IDENTITY;
        let piece = self.pieces.as_ref().map(|pieces| pieces.label_at(p, 8));
        // Root outwards: out = A_1 ∘ A_2 ∘ …, so the bend nearest the root acts last.
        for (index, bend) in self.bends.iter().enumerate() {
            let s = bend.across_of(p);
            let chords = stations.get(index).copied().unwrap_or(0);
            let step = match (&self.pieces, piece) {
                (None, _) => bend.chord_motion(s, self.mid, chords),
                (Some(pieces), Some(piece)) => {
                    let far =
                        piece.is_some_and(|l| bend.far.get(l as usize).copied().unwrap_or(false));
                    let near = piece == Some(bend.near);
                    match (far, pieces.in_zone(&bend.zone, p)) {
                        (true, true) => bend.chord_motion(s, self.mid, chords),
                        // Beyond the bend but not in its zone: turned rigidly with its far edge.
                        (true, false) => bend.motion(s.max(bend.half), self.mid),
                        (false, true) if near => bend.chord_motion(s, self.mid, chords),
                        _ => IDENTITY,
                    }
                }
                (Some(_), None) => IDENTITY,
            };
            out = compose(&out, &step);
        }
        out
    }

    /// Where the flat point `p` goes.
    pub fn point(&self, p: [f64; 3]) -> [f64; 3] {
        apply(&self.motion([p[0], p[1]]), p)
    }

    /// [`SheetFold::fold_mesh`] on flat buffers: `x, y, z` a vertex and three indices a triangle.
    pub fn fold_buffers(
        &self,
        positions: &[f64],
        triangles: &[u32],
        tolerance: f64,
    ) -> (Vec<f64>, Vec<u32>) {
        let (positions, triangles) = self.fold_mesh(
            positions.as_chunks::<3>().0,
            triangles.as_chunks::<3>().0,
            tolerance,
        );
        (
            positions.into_iter().flatten().collect(),
            triangles.into_iter().flatten().collect(),
        )
    }

    /// A triangle mesh of the flat cut where the bends' zones need it to follow the cylinder
    /// within `tolerance` (its chords across each zone), and every vertex folded onto those
    /// chords: the same for every mesh of the sheet, so one under another's face stays under it
    /// however coarse the chords. A cut edge's new vertex is shared by both triangles on it, so a
    /// closed mesh stays closed.
    pub fn fold_mesh(
        &self,
        positions: &[[f64; 3]],
        triangles: &[[u32; 3]],
        tolerance: f64,
    ) -> (Vec<[f64; 3]>, Vec<[u32; 3]>) {
        let mut positions = positions.to_vec();
        let mut triangles = triangles.to_vec();
        let tolerance = if tolerance.is_finite() && tolerance > 0.0 {
            tolerance
        } else {
            0.01
        };
        let mut stations = Vec::with_capacity(self.bends.len());
        for bend in &self.bends {
            // Chords of the neutral circle within the tolerance, the outer face's included.
            let step = 2.0 * (1.0 - tolerance / bend.radius).clamp(-1.0, 1.0).det_acos();
            let pieces = if step > 1e-6 {
                (bend.angle / step).ceil()
            } else {
                64.0
            };
            let pieces = (pieces as usize).clamp(1, 256);
            for i in 0..=pieces {
                let at = -bend.half + 2.0 * bend.half * i as f64 / pieces as f64;
                (positions, triangles) = cut(&positions, &triangles, bend, at);
            }
            stations.push(pieces);
        }
        let folded = positions
            .iter()
            .map(|p| apply(&self.motion_with([p[0], p[1]], &stations), *p))
            .collect();
        (folded, triangles)
    }
}

/// Of `candidates`, the point farthest outside every bend's zone (the first of equals): a root
/// that no bend moves. `None` for no candidate or a number not finite.
pub fn farthest_from(bends: &[SheetBend], candidates: &[[f64; 2]]) -> Option<[f64; 2]> {
    let mut best: Option<([f64; 2], f64)> = None;
    for &c in candidates {
        if !c.iter().all(|v| v.is_finite()) {
            return None;
        }
        let mut clearance = f64::INFINITY;
        for bend in bends {
            let length = bend.direction[0].det_hypot(bend.direction[1]);
            if !(length > 1e-12 && bend.radius.is_finite() && bend.angle.is_finite()) {
                return None;
            }
            let across = [-bend.direction[1] / length, bend.direction[0] / length];
            let s =
                ((c[0] - bend.origin[0]) * across[0] + (c[1] - bend.origin[1]) * across[1]).abs();
            clearance = clearance.min(s - 0.5 * bend.angle.abs() * bend.radius);
        }
        if best.is_none_or(|(_, b)| clearance > b) {
            best = Some((c, clearance));
        }
    }
    best.map(|(c, _)| c)
}

/// No piece: outside the sheet or on a bend segment.
const NO_PIECE: u32 = u32::MAX;

/// At most this many cells in a sheet's grid.
const MAX_CELLS: f64 = 4.0e6;

/// A sheet split into pieces by its bend segments: a grid of square cells, each labelled with its
/// piece, or [`NO_PIECE`] outside the sheet or on a segment.
#[derive(Clone, Debug)]
struct Pieces {
    min: [f64; 2],
    cell: f64,
    nx: usize,
    ny: usize,
    label: Vec<u32>,
}

impl Pieces {
    /// The pieces of the sheet inside `outline` (even-odd) cut by `segments`, with each piece's
    /// size in cells.
    #[allow(clippy::neg_cmp_op_on_partial_ord)] // `!(size > 0)`: a NaN is no sheet either
    fn build(
        outline: &[Vec<[f64; 2]>],
        segments: &[([f64; 2], [f64; 2])],
    ) -> Option<(Pieces, Vec<usize>)> {
        let mut lo = [f64::INFINITY; 2];
        let mut hi = [f64::NEG_INFINITY; 2];
        for p in outline.iter().flatten() {
            if !(p[0].is_finite() && p[1].is_finite()) {
                return None;
            }
            lo = [lo[0].min(p[0]), lo[1].min(p[1])];
            hi = [hi[0].max(p[0]), hi[1].max(p[1])];
        }
        let size = [hi[0] - lo[0], hi[1] - lo[1]];
        if !(size[0] > 1e-9 && size[1] > 1e-9) {
            return None;
        }
        let cell = (size[0].max(size[1]) / 1500.0)
            .max((size[0] * size[1] / MAX_CELLS).sqrt())
            .max(1e-4);
        let nx = (size[0] / cell).ceil() as usize + 6;
        let ny = (size[1] / cell).ceil() as usize + 6;
        let min = [lo[0] - 3.0 * cell, lo[1] - 3.0 * cell];
        let mut inside = vec![false; nx * ny];
        // Even-odd scanlines through the cells' centres.
        let mut xs = Vec::new();
        for j in 0..ny {
            let y = min[1] + (j as f64 + 0.5) * cell;
            xs.clear();
            for ring in outline {
                for (a, b) in ring.iter().zip(ring.iter().cycle().skip(1)) {
                    if (a[1] > y) != (b[1] > y) {
                        xs.push(a[0] + (y - a[1]) * (b[0] - a[0]) / (b[1] - a[1]));
                    }
                }
            }
            xs.sort_by(f64::total_cmp);
            for pair in xs.chunks(2) {
                let [x0, x1] = pair else { continue };
                let i0 = ((x0 - min[0]) / cell - 0.5).ceil().max(0.0) as usize;
                let i1 = ((x1 - min[0]) / cell - 0.5).floor();
                if i1 < 0.0 {
                    continue;
                }
                for i in i0..=(i1 as usize).min(nx - 1) {
                    if let Some(cell) = inside.get_mut(j * nx + i) {
                        *cell = true;
                    }
                }
            }
        }
        // The segments, a cell beyond each end so they meet the outline, as walls.
        let reach = 0.75 * cell;
        for &(a, b) in segments {
            let d = [b[0] - a[0], b[1] - a[1]];
            let length = d[0].det_hypot(d[1]);
            if !(length > 1e-12) {
                return None;
            }
            let u = [d[0] / length, d[1] / length];
            let a = [a[0] - u[0] * 2.0 * cell, a[1] - u[1] * 2.0 * cell];
            let length = length + 4.0 * cell;
            let i0 = ((a[0].min(a[0] + u[0] * length) - reach - min[0]) / cell)
                .floor()
                .max(0.0) as usize;
            let i1 = ((a[0].max(a[0] + u[0] * length) + reach - min[0]) / cell)
                .ceil()
                .max(0.0) as usize;
            let j0 = ((a[1].min(a[1] + u[1] * length) - reach - min[1]) / cell)
                .floor()
                .max(0.0) as usize;
            let j1 = ((a[1].max(a[1] + u[1] * length) + reach - min[1]) / cell)
                .ceil()
                .max(0.0) as usize;
            for j in j0..j1.min(ny) {
                for i in i0..i1.min(nx) {
                    let c = [
                        min[0] + (i as f64 + 0.5) * cell - a[0],
                        min[1] + (j as f64 + 0.5) * cell - a[1],
                    ];
                    let t = (c[0] * u[0] + c[1] * u[1]).clamp(0.0, length);
                    let off = [c[0] - u[0] * t, c[1] - u[1] * t];
                    if off[0] * off[0] + off[1] * off[1] <= reach * reach
                        && let Some(cell) = inside.get_mut(j * nx + i)
                    {
                        *cell = false;
                    }
                }
            }
        }
        // Pieces: cells joined across their sides.
        let mut label = vec![NO_PIECE; nx * ny];
        let mut sizes = Vec::new();
        let mut stack = Vec::new();
        for start in 0..label.len() {
            if !inside.get(start).copied().unwrap_or(false)
                || label.get(start).is_none_or(|l| *l != NO_PIECE)
            {
                continue;
            }
            let id = sizes.len() as u32;
            let mut count = 0usize;
            if let Some(l) = label.get_mut(start) {
                *l = id;
            }
            stack.push(start);
            while let Some(c) = stack.pop() {
                count += 1;
                let (i, j) = (c % nx, c / nx);
                let mut visit = |n: usize| {
                    if inside.get(n).copied().unwrap_or(false)
                        && let Some(l) = label.get_mut(n).filter(|l| **l == NO_PIECE)
                    {
                        *l = id;
                        stack.push(n);
                    }
                };
                if i > 0 {
                    visit(c - 1);
                }
                if i + 1 < nx {
                    visit(c + 1);
                }
                if j > 0 {
                    visit(c - nx);
                }
                if j + 1 < ny {
                    visit(c + nx);
                }
            }
            sizes.push(count);
        }
        if sizes.is_empty() {
            return None;
        }
        Some((
            Pieces {
                min,
                cell,
                nx,
                ny,
                label,
            },
            sizes,
        ))
    }

    /// The cells of `bend`'s zone reached from its segment through the sheet: its band (where
    /// `|across| < half`, a cell's width more), flooded from the cells beside the segment.
    fn zone(&self, bend: &Prepared) -> Vec<bool> {
        let mut zone = vec![false; self.label.len()];
        let band = bend.half + self.cell;
        let centre = |c: usize| {
            [
                self.min[0] + ((c % self.nx) as f64 + 0.5) * self.cell,
                self.min[1] + ((c / self.nx) as f64 + 0.5) * self.cell,
            ]
        };
        let in_band = |c: usize| {
            self.label.get(c).is_some_and(|l| *l != NO_PIECE)
                && bend.across_of(centre(c)).abs() < band
        };
        // Seeds: sheet cells beside the segment, on both sides.
        let mut stack = Vec::new();
        let steps = (bend.extent / self.cell).ceil() as usize + 1;
        for k in 0..=steps {
            let u = (bend.extent * k as f64 / steps as f64).min(bend.extent);
            for sign in [-1.0, 1.0] {
                for d in [0.5, 1.5, 2.5] {
                    let at = [
                        bend.origin[0] + bend.along[0] * u + sign * bend.across[0] * d * self.cell,
                        bend.origin[1] + bend.along[1] * u + sign * bend.across[1] * d * self.cell,
                    ];
                    if let Some(c) = self.cell_of(at).filter(|&c| in_band(c))
                        && let Some(z) = zone.get_mut(c).filter(|z| !**z)
                    {
                        *z = true;
                        stack.push(c);
                    }
                }
            }
        }
        while let Some(c) = stack.pop() {
            let (i, j) = (c % self.nx, c / self.nx);
            let next = [
                (i > 0).then(|| c - 1),
                (i + 1 < self.nx).then(|| c + 1),
                (j > 0).then(|| c - self.nx),
                (j + 1 < self.ny).then(|| c + self.nx),
            ];
            for n in next.into_iter().flatten() {
                if in_band(n)
                    && let Some(z) = zone.get_mut(n).filter(|z| !**z)
                {
                    *z = true;
                    stack.push(n);
                }
            }
        }
        zone
    }

    /// The cell under `p`, if it is in the grid.
    fn cell_of(&self, p: [f64; 2]) -> Option<usize> {
        let fi = ((p[0] - self.min[0]) / self.cell).floor();
        let fj = ((p[1] - self.min[1]) / self.cell).floor();
        if !(fi.is_finite() && fj.is_finite() && fi >= 0.0 && fj >= 0.0) {
            return None;
        }
        let (i, j) = (fi as usize, fj as usize);
        (i < self.nx && j < self.ny).then(|| j * self.nx + i)
    }

    /// Whether `p` is in `zone`: its cell, or, off the sheet (its edge, a segment), one within
    /// two cells of it.
    fn in_zone(&self, zone: &[bool], p: [f64; 2]) -> bool {
        let Some(c) = self.cell_of(p) else {
            return false;
        };
        if zone.get(c).copied().unwrap_or(false) {
            return true;
        }
        if self.label.get(c).is_none_or(|l| *l != NO_PIECE) {
            return false;
        }
        let (i, j) = ((c % self.nx) as i64, (c / self.nx) as i64);
        (-2..=2i64).any(|dj| {
            (-2..=2i64).any(|di| {
                let (x, y) = (i + di, j + dj);
                x >= 0
                    && y >= 0
                    && (x as usize) < self.nx
                    && (y as usize) < self.ny
                    && zone
                        .get(y as usize * self.nx + x as usize)
                        .copied()
                        .unwrap_or(false)
            })
        })
    }

    /// The piece under `p`, else the nearest within `search` cells.
    fn label_at(&self, p: [f64; 2], search: usize) -> Option<u32> {
        let fi = ((p[0] - self.min[0]) / self.cell).floor();
        let fj = ((p[1] - self.min[1]) / self.cell).floor();
        if !(fi.is_finite() && fj.is_finite()) {
            return None;
        }
        let (ci, cj) = (fi as i64, fj as i64);
        let mut best: Option<(i64, u32)> = None;
        for r in 0..=search as i64 {
            for j in cj - r..=cj + r {
                for i in ci - r..=ci + r {
                    if (j - cj).abs() != r && (i - ci).abs() != r {
                        continue;
                    }
                    if i < 0 || j < 0 || i >= self.nx as i64 || j >= self.ny as i64 {
                        continue;
                    }
                    let Some(&l) = self.label.get(j as usize * self.nx + i as usize) else {
                        continue;
                    };
                    let d = (i - ci).pow(2) + (j - cj).pow(2);
                    if l != NO_PIECE && best.is_none_or(|(bd, _)| d < bd) {
                        best = Some((d, l));
                    }
                }
            }
            if best.is_some() {
                break;
            }
        }
        best.map(|(_, l)| l)
    }
}

/// `a ∘ b`: apply `b`, then `a`.
pub fn compose(a: &Motion, b: &Motion) -> Motion {
    let mut out = [[0.0; 4]; 3];
    for (row, ra) in out.iter_mut().zip(a.iter()) {
        for (j, value) in row.iter_mut().enumerate() {
            let mut sum = if j == 3 { ra[3] } else { 0.0 };
            for (aik, bk) in ra.iter().zip(b.iter()) {
                sum += aik * bk.get(j).copied().unwrap_or(0.0);
            }
            *value = sum;
        }
    }
    out
}

/// The motion applied to a point.
pub fn apply(m: &Motion, p: [f64; 3]) -> [f64; 3] {
    let row = |r: &[f64; 4]| r[0] * p[0] + r[1] * p[1] + r[2] * p[2] + r[3];
    [row(&m[0]), row(&m[1]), row(&m[2])]
}

/// The mesh cut along the line `across = at` of `bend`: a triangle the line crosses becomes the
/// pieces on either side, each edge's crossing one shared vertex.
fn cut(
    positions: &[[f64; 3]],
    triangles: &[[u32; 3]],
    bend: &Prepared,
    at: f64,
) -> (Vec<[f64; 3]>, Vec<[u32; 3]>) {
    const ON: f64 = 1e-9;
    let mut out_positions = positions.to_vec();
    let mut out = Vec::with_capacity(triangles.len());
    let mut crossings: std::collections::HashMap<(u32, u32), u32> =
        std::collections::HashMap::new();
    let side: Vec<f64> = positions
        .iter()
        .map(|p| bend.across_of([p[0], p[1]]) - at)
        .collect();
    let mut crossing = |a: u32, b: u32, out_positions: &mut Vec<[f64; 3]>| -> Option<u32> {
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(index) = crossings.get(&key) {
            return Some(*index);
        }
        let (fa, fb) = (*side.get(a as usize)?, *side.get(b as usize)?);
        let (pa, pb) = (*positions.get(a as usize)?, *positions.get(b as usize)?);
        let t = fa / (fa - fb);
        let p = [
            pa[0] + (pb[0] - pa[0]) * t,
            pa[1] + (pb[1] - pa[1]) * t,
            pa[2] + (pb[2] - pa[2]) * t,
        ];
        let index = u32::try_from(out_positions.len()).ok()?;
        out_positions.push(p);
        crossings.insert(key, index);
        Some(index)
    };
    for &[a, b, c] in triangles {
        let (Some(&fa), Some(&fb), Some(&fc)) = (
            side.get(a as usize),
            side.get(b as usize),
            side.get(c as usize),
        ) else {
            continue;
        };
        let sign = |f: f64| {
            if f > ON {
                1
            } else if f < -ON {
                -1
            } else {
                0
            }
        };
        let s = [sign(fa), sign(fb), sign(fc)];
        if !(s.contains(&1) && s.contains(&-1)) {
            out.push([a, b, c]);
            continue;
        }
        // Rotate so the lone vertex (the one alone on its side, or the one on the line) leads.
        let turns = [
            ([a, b, c], [s[0], s[1], s[2]]),
            ([b, c, a], [s[1], s[2], s[0]]),
            ([c, a, b], [s[2], s[0], s[1]]),
        ];
        let ([p, q, r], [lone, _, _]) = turns
            .iter()
            .find(|(_, t)| t[0] == 0)
            .or_else(|| turns.iter().find(|(_, t)| t[1] == t[2]))
            .copied()
            .unwrap_or(turns[0]);
        if lone == 0 {
            // The line runs through a vertex and across the opposite edge: two triangles.
            let Some(m) = crossing(q, r, &mut out_positions) else {
                out.push([a, b, c]);
                continue;
            };
            out.push([p, q, m]);
            out.push([p, m, r]);
        } else {
            let (Some(m), Some(n)) = (
                crossing(p, q, &mut out_positions),
                crossing(r, p, &mut out_positions),
            ) else {
                out.push([a, b, c]);
                continue;
            };
            out.push([p, m, n]);
            out.push([m, q, r]);
            out.push([m, r, n]);
        }
    }
    (out_positions, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn quarter(radius: f64) -> SheetFold {
        let bend = SheetBend {
            origin: [0.0, 0.0],
            direction: [0.0, 1.0],
            angle: std::f64::consts::FRAC_PI_2,
            radius,
        };
        SheetFold::new(&[bend], [-10.0, 0.0], 0.0).unwrap()
    }

    fn close(a: [f64; 3], b: [f64; 3]) -> bool {
        (0..3).all(|i| (a[i] - b[i]).abs() < 1e-9)
    }

    #[test]
    fn the_root_side_stays_and_the_far_side_stands_up() {
        let fold = quarter(2.0);
        let half = 0.5 * std::f64::consts::FRAC_PI_2 * 2.0;
        assert!(close(fold.point([-5.0, 3.0, 0.0]), [-5.0, 3.0, 0.0]));
        // The zone's far edge sits a radius over and a radius up from its near edge.
        assert!(close(fold.point([half, 1.0, 0.0]), [-half + 2.0, 1.0, 2.0]));
        // Beyond it the sheet runs straight up.
        assert!(close(
            fold.point([half + 3.0, 1.0, 0.0]),
            [-half + 2.0, 1.0, 5.0]
        ));
        // A point above the sheet's middle ends up on the inside of the turn.
        assert!(close(
            fold.point([half + 3.0, 1.0, 0.1]),
            [-half + 1.9, 1.0, 5.0]
        ));
    }

    #[test]
    fn a_negative_angle_folds_down_and_lengths_along_the_neutral_surface_keep() {
        let bend = SheetBend {
            origin: [0.0, 0.0],
            direction: [0.0, 1.0],
            angle: -std::f64::consts::FRAC_PI_2,
            radius: 1.0,
        };
        let fold = SheetFold::new(&[bend], [-10.0, 0.0], 0.0).unwrap();
        let far = fold.point([10.0, 0.0, 0.0]);
        assert!(far[2] < -5.0, "{far:?}");
        // Walk along the neutral surface in small steps: the folded path is as long as the flat.
        let mut length = 0.0;
        let mut last = fold.point([-2.0, 0.0, 0.0]);
        for i in 1..=4000 {
            let p = fold.point([-2.0 + 4.0 * f64::from(i) / 4000.0, 0.0, 0.0]);
            length += (0..3)
                .map(|k| (p[k] - last[k]) * (p[k] - last[k]))
                .sum::<f64>()
                .sqrt();
            last = p;
        }
        assert!((length - 4.0).abs() < 1e-6, "{length}");
    }

    #[test]
    fn two_bends_compose_from_the_root_outwards() {
        let pi = std::f64::consts::PI;
        let bends = [
            SheetBend {
                origin: [0.0, 0.0],
                direction: [0.0, 1.0],
                angle: pi / 2.0,
                radius: 1.0,
            },
            SheetBend {
                origin: [10.0, 0.0],
                direction: [0.0, 1.0],
                angle: pi / 2.0,
                radius: 1.0,
            },
        ];
        let fold = SheetFold::new(&bends, [-5.0, 0.0], 0.0).unwrap();
        // After two quarter turns the far end runs back over the root side, upside down.
        let a = fold.point([20.0, 0.0, 0.0]);
        let b = fold.point([25.0, 0.0, 0.0]);
        assert!(
            b[0] < a[0] - 4.99 && (a[2] - b[2]).abs() < 1e-9,
            "{a:?} {b:?}"
        );
        let m = fold.motion([25.0, 0.0]);
        assert!(
            (m[2][2] + 1.0).abs() < 1e-9,
            "the far end's normal points down: {m:?}"
        );
    }

    #[test]
    fn a_folded_mesh_is_cut_across_the_zone_and_stays_welded() {
        let fold = quarter(2.0);
        // One long quad across the bend.
        let positions = [
            [-5.0, 0.0, 0.0],
            [5.0, 0.0, 0.0],
            [5.0, 1.0, 0.0],
            [-5.0, 1.0, 0.0],
        ];
        let triangles = [[0, 1, 2], [0, 2, 3]];
        let (folded, cut) = fold.fold_mesh(&positions, &triangles, 0.01);
        let flat = fold.fold_buffers(positions.as_flattened(), triangles.as_flattened(), 0.01);
        assert_eq!(flat, (folded.concat(), cut.concat()));
        assert!(cut.len() > 10, "the zone is cut into chords: {}", cut.len());
        // Every edge inside is shared by two triangles: no crack.
        let mut edges = std::collections::HashMap::new();
        for t in &cut {
            for i in 0..3 {
                let (a, b) = (t[i], t[(i + 1) % 3]);
                *edges
                    .entry(if a < b { (a, b) } else { (b, a) })
                    .or_insert(0) += 1;
            }
        }
        let boundary = edges.values().filter(|n| **n == 1).count();
        let inner = edges.values().filter(|n| **n == 2).count();
        assert!(edges.values().all(|n| *n <= 2) && inner > 0 && boundary > 0);
        // The far end stands up.
        assert!(folded.iter().any(|p| p[2] > 4.0));
    }

    #[test]
    fn a_layer_just_under_a_face_stays_under_its_chords() {
        let fold = quarter(2.0);
        let q = std::f64::consts::FRAC_PI_4;
        // The outer face (z -0.1, radius 2.1) and, 10 µm inside it, a small piece of a layer
        // halfway between two stations: a tolerance of 0.05 draws the zone in four chords, a
        // quarter of pi wide, which sag 36 µm below the face's arc.
        let face = [
            [-5.0, 0.0, -0.1],
            [5.0, 0.0, -0.1],
            [5.0, 1.0, -0.1],
            [-5.0, 1.0, -0.1],
        ];
        let (face_folded, _) = fold.fold_mesh(&face, &[[0, 1, 2], [0, 2, 3]], 0.05);
        assert!(face_folded.len() > 4);
        let layer = [
            [q / 2.0, 0.5, -0.09],
            [q / 2.0 + 0.01, 0.5, -0.09],
            [q / 2.0, 0.6, -0.09],
        ];
        let (folded, _) = fold.fold_mesh(&layer, &[[0, 1, 2]], 0.05);
        // It lies on the chord between its stations' images, at its own depth.
        let (a, b) = (fold.point([0.0, 0.5, -0.09]), fold.point([q, 0.5, -0.09]));
        let middle = [0.5 * (a[0] + b[0]), 0.5, 0.5 * (a[2] + b[2])];
        assert!(close(folded[0], middle), "{:?} {middle:?}", folded[0]);
        // On the inside of the face's chord there (the exact arc would be outside it).
        let (fa, fb) = (fold.point([0.0, 0.5, -0.1]), fold.point([q, 0.5, -0.1]));
        let side =
            |p: [f64; 3]| (fb[0] - fa[0]) * (p[2] - fa[2]) - (fb[2] - fa[2]) * (p[0] - fa[0]);
        let inside = side(fold.point([q / 2.0, 0.5, 0.0]));
        assert!(
            side(folded[0]) * inside > 0.0,
            "the layer is outside the face"
        );
        assert!(
            side(fold.point(layer[0])) * inside < 0.0,
            "the exact arc no longer pokes out: the test shows nothing"
        );
    }

    #[test]
    fn the_root_is_the_candidate_farthest_from_the_bends() {
        let bend = SheetBend {
            origin: [0.0, 0.0],
            direction: [0.0, 1.0],
            angle: 1.0,
            radius: 1.0,
        };
        assert_eq!(
            farthest_from(&[bend], &[[0.1, 0.0], [-3.0, 5.0], [2.0, 0.0]]),
            Some([-3.0, 5.0])
        );
        assert_eq!(farthest_from(&[bend], &[]), None);
    }

    /// A 40 × 40 frame with a 20 × 30 window, and a 6 mm tail from the window's bottom edge up
    /// into it, bent a quarter turn up 5 mm above the frame.
    fn frame_with_tail() -> Vec<Vec<[f64; 2]>> {
        vec![
            vec![[0.0, 0.0], [40.0, 0.0], [40.0, 40.0], [0.0, 40.0]],
            vec![
                [10.0, 5.0],
                [17.0, 5.0],
                [17.0, 30.0],
                [23.0, 30.0],
                [23.0, 5.0],
                [30.0, 5.0],
                [30.0, 35.0],
                [10.0, 35.0],
            ],
        ]
    }

    #[test]
    fn on_a_sheet_a_bend_moves_only_the_piece_beyond_it() {
        let bend = SheetBend {
            origin: [17.0, 10.0],
            direction: [6.0, 0.0],
            angle: std::f64::consts::FRAC_PI_2,
            radius: 1.0,
        };
        let fold = SheetFold::on_sheet(&[bend], &frame_with_tail(), 0.0).unwrap();
        // The frame beside the bend line stays, on both sides of it.
        for p in [
            [5.0, 10.0, 0.0],
            [35.0, 10.0, 0.0],
            [20.0, 2.0, 0.0],
            [5.0, 38.0, 0.0],
        ] {
            assert!(
                close(fold.point(p), p),
                "{p:?} moved to {:?}",
                fold.point(p)
            );
        }
        // The tail's end stands up.
        let tip = fold.point([20.0, 30.0, 0.0]);
        assert!(tip[2] > 15.0 && (tip[0] - 20.0).abs() < 1e-9, "{tip:?}");
        // The infinite line would have lifted the frame's top too.
        let whole = SheetFold::new(&[bend], [20.0, 0.0], 0.0).unwrap();
        assert!(whole.point([5.0, 38.0, 0.0])[2] > 10.0);
    }

    #[test]
    fn on_a_sheet_a_far_piece_wider_than_the_segment_bends_with_it() {
        // A 6 mm strip bent across at y = 10, widening to 16 mm half a millimetre beyond: the
        // wide part's corners lie in the bend's zone and curl with the strip.
        let sheet = vec![vec![
            [17.0, 0.0],
            [23.0, 0.0],
            [23.0, 10.5],
            [28.0, 10.5],
            [28.0, 20.0],
            [12.0, 20.0],
            [12.0, 10.5],
            [17.0, 10.5],
        ]];
        let bend = SheetBend {
            origin: [17.0, 10.0],
            direction: [6.0, 0.0],
            angle: std::f64::consts::FRAC_PI_2,
            radius: 1.0,
        };
        let fold = SheetFold::on_sheet(&[bend], &sheet, 0.0).unwrap();
        // The wide part is the larger piece and stays; the strip folds. Points one distance
        // across the line, inside and beside the segment, move alike: the wide part's corners
        // are in the zone (on the near side) and bend with the strip.
        let inside = fold.point([20.0, 10.6, 0.0]);
        let beside = fold.point([13.0, 10.6, 0.0]);
        assert!(
            close([inside[0] - 7.0, inside[1], inside[2]], beside),
            "{inside:?} {beside:?}"
        );
        assert!(inside[2].abs() > 1e-3, "the zone does not bend: {inside:?}");
    }

    #[test]
    fn on_a_sheet_a_segment_that_splits_nothing_is_refused() {
        // A short segment in the middle of a plate leaves it one piece.
        let plate = vec![vec![[0.0, 0.0], [40.0, 0.0], [40.0, 40.0], [0.0, 40.0]]];
        let bend = SheetBend {
            origin: [15.0, 20.0],
            direction: [10.0, 0.0],
            angle: 1.0,
            radius: 1.0,
        };
        assert!(SheetFold::on_sheet(&[bend], &plate, 0.0).is_none());
        // Across the whole plate it splits it: the larger side stays.
        let bend = SheetBend {
            origin: [0.0, 30.0],
            direction: [40.0, 0.0],
            angle: 1.0,
            radius: 1.0,
        };
        let fold = SheetFold::on_sheet(&[bend], &plate, 0.0).unwrap();
        assert!(close(fold.point([5.0, 5.0, 0.0]), [5.0, 5.0, 0.0]));
        assert!(fold.point([5.0, 39.0, 0.0])[2] > 1.0);
    }

    #[test]
    fn bad_numbers_are_refused() {
        let bend = SheetBend {
            origin: [0.0, 0.0],
            direction: [0.0, 0.0],
            angle: 1.0,
            radius: 1.0,
        };
        assert!(SheetFold::new(&[bend], [1.0, 1.0], 0.0).is_none());
        let bend = SheetBend {
            origin: [0.0, f64::NAN],
            direction: [0.0, 1.0],
            angle: 1.0,
            radius: 1.0,
        };
        assert!(SheetFold::new(&[bend], [1.0, 1.0], 0.0).is_none());
        let bend = SheetBend {
            origin: [0.0, 0.0],
            direction: [0.0, 1.0],
            angle: 1.0,
            radius: 0.0,
        };
        assert!(SheetFold::new(&[bend], [1.0, 1.0], 0.0).is_none());
    }
}
