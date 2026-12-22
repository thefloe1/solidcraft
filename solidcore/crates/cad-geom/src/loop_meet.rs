//! How closed outlines in the plane meet: whether two cross, hold one another or lie apart,
//! whether one crosses itself, and an outline's part in a convex one. A circuit board's copper is
//! cut to its drilled holes and its solder mask's openings by these.
//!
//! An outline is a closed polyline, its last point joined to its first, or a [`Loop2`]. Every
//! function takes plain values and returns a value or `None`; none panics. The tests are on plain
//! floating-point signs, not at proved bounds.

use crate::Aabb2;
use crate::plate_layout::clip_half_plane_parts;
use crate::prelude::*;
use crate::ring::{Ring, around};
use cad_values::{Loop2, Vec2};

/// The chord error (mm) of the corners a convex loop is read at.
const CONVEX_CHORD: f64 = 1e-3;

/// How two closed polylines lie.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Meeting {
    /// Neither holds the other and no edges meet.
    Apart,
    /// Their edges cross or touch.
    Cross,
    /// The second lies inside the first.
    Holds,
    /// The first lies inside the second.
    Within,
}

/// How the closed polylines `a` and `b` lie. An empty one is apart from everything.
#[must_use]
pub fn polylines_meet(a: &[Vec2], b: &[Vec2]) -> Meeting {
    let (Some(&a0), Some(&b0)) = (a.first(), b.first()) else {
        return Meeting::Apart;
    };
    if polylines_cross(a, b) {
        return Meeting::Cross;
    }
    // With no edges crossing, one point of each tells for all of it.
    if Ring::new(a.to_vec()).contains(b0) {
        Meeting::Holds
    } else if Ring::new(b.to_vec()).contains(a0) {
        Meeting::Within
    } else {
        Meeting::Apart
    }
}

/// Which side of the line from `p` to `q` the point `r` is on, by sign: positive to its left.
fn side(p: Vec2, q: Vec2, r: Vec2) -> f64 {
    (q - p).cross(r - p)
}

/// Whether an edge of one closed polyline crosses or touches an edge of the other.
#[must_use]
pub fn polylines_cross(a: &[Vec2], b: &[Vec2]) -> bool {
    // Only the edges of `a` within `b`'s box can cross it: an outline may have thousands.
    let bounds: Aabb2 = b.iter().copied().collect();
    around(a)
        .filter(|&(&p, &q)| [p, q].into_iter().collect::<Aabb2>().meets(&bounds))
        .any(|(&p, &q)| {
            around(b).any(|(&r, &t)| {
                let (d1, d2) = (side(p, q, r), side(p, q, t));
                let (d3, d4) = (side(r, t, p), side(r, t, q));
                // All four zero: edges on one line, which need not reach each other.
                d1 * d2 <= 0.0
                    && d3 * d4 <= 0.0
                    && (d1 != 0.0 || d2 != 0.0 || d3 != 0.0 || d4 != 0.0)
            })
        })
}

/// Whether two edges of the closed polyline cross, each passing through the other: edges that
/// only touch do not.
#[must_use]
pub fn polyline_crosses_itself(points: &[Vec2]) -> bool {
    let mut edges: Vec<(Vec2, Vec2)> = around(points).map(|(&a, &b)| (a, b)).collect();
    // By their least x, so each is held only against those that start before it ends.
    edges.sort_by(|(a, b), (c, d)| a.x.min(b.x).total_cmp(&c.x.min(d.x)));
    edges.iter().enumerate().any(|(i, &(p, q))| {
        edges
            .iter()
            .skip(i + 1)
            .take_while(|(r, t)| r.x.min(t.x) <= p.x.max(q.x))
            .any(|&(r, t)| {
                r.y.min(t.y) <= p.y.max(q.y)
                    && p.y.min(q.y) <= r.y.max(t.y)
                    && side(p, q, r) * side(p, q, t) < 0.0
                    && side(r, t, p) * side(r, t, q) < 0.0
            })
    })
}

/// The edges of `clip` as it runs, when it is convex, and its sense: 1 counter-clockwise, -1
/// clockwise.
fn convex_edges(clip: &Loop2) -> Option<(Vec<(Vec2, Vec2)>, f64)> {
    let corners = clip.polyline(CONVEX_CHORD);
    if corners.len() < 3 {
        return None;
    }
    let turns: Vec<f64> = corners
        .corners()
        .map(|(a, b, c)| (*b - *a).cross(*c - *b))
        .collect();
    let sense = if turns.iter().sum::<f64>() > 0.0 {
        1.0
    } else {
        -1.0
    };
    let convex = turns.iter().all(|turn| sense * turn >= -1e-12);
    convex.then(|| (corners.edges().map(|(&a, &b)| (a, b)).collect(), sense))
}

/// `subject` clipped to the convex loop `clip` (either way round), one edge's half-plane at a
/// time: each piece left, as its own loop (a subject that meets `clip` twice is two pieces).
/// `None` when `clip` is not convex; no pieces when nothing is left.
#[must_use]
pub fn clip_by_convex(subject: &Loop2, clip: &Loop2) -> Option<Vec<Loop2>> {
    let (edges, sense) = convex_edges(clip)?;
    let mut kept = vec![subject.clone()];
    for (a, b) in edges {
        // Right of a counter-clockwise loop's edge is outside, left of a clockwise one's.
        let edge = (b - a) * sense;
        let outward = Vec2::new(edge.y, -edge.x);
        if outward.length() <= 1e-12 {
            continue;
        }
        kept = kept
            .iter()
            .flat_map(|piece| clip_half_plane_parts(piece, a, outward))
            .collect();
        if kept.is_empty() {
            break;
        }
    }
    Some(kept)
}

/// Whether all of `points` lie in the convex loop `clip` (either way round), or within
/// `tolerance` of it. `false` when `clip` is not convex.
#[must_use]
pub fn covered_by_convex(points: &[Vec2], clip: &Loop2, tolerance: f64) -> bool {
    convex_edges(clip).is_some_and(|(edges, sense)| {
        points.iter().all(|p| {
            edges.iter().all(|&(a, b)| {
                let length = (b - a).length();
                length <= 1e-12 || sense * side(a, b, *p) / length >= -tolerance
            })
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn points(at: &[[f64; 2]]) -> Vec<Vec2> {
        at.iter().map(|p| Vec2::new(p[0], p[1])).collect()
    }

    fn square(x0: f64, y0: f64, x1: f64, y1: f64) -> Vec<Vec2> {
        points(&[[x0, y0], [x1, y0], [x1, y1], [x0, y1]])
    }

    fn reversed(mut at: Vec<Vec2>) -> Vec<Vec2> {
        at.reverse();
        at
    }

    #[test]
    fn outlines_cross_hold_or_lie_apart() {
        let big = square(0.0, 0.0, 10.0, 10.0);
        let small = square(1.0, 1.0, 2.0, 2.0);
        assert_eq!(polylines_meet(&big, &small), Meeting::Holds);
        assert_eq!(polylines_meet(&small, &big), Meeting::Within);
        let over = square(9.0, 1.0, 12.0, 2.0);
        assert_eq!(polylines_meet(&big, &over), Meeting::Cross);
        let far = square(20.0, 1.0, 22.0, 2.0);
        assert_eq!(polylines_meet(&big, &far), Meeting::Apart);
        assert_eq!(polylines_meet(&big, &[]), Meeting::Apart);
        assert_eq!(polylines_meet(&[], &big), Meeting::Apart);
        // Touching with a corner is meeting; edges on one line that do not reach is not.
        assert!(polylines_cross(
            &big,
            &points(&[[10.0, 5.0], [12.0, 4.0], [12.0, 6.0]])
        ));
        assert!(!polylines_cross(&big, &square(12.0, 0.0, 14.0, 10.0)));
    }

    #[test]
    fn a_figure_of_eight_crosses_itself() {
        let eight = points(&[[0.0, 0.0], [2.0, 2.0], [2.0, 0.0], [0.0, 2.0]]);
        assert!(polyline_crosses_itself(&eight));
        assert!(polyline_crosses_itself(&reversed(eight)));
        assert!(!polyline_crosses_itself(&square(0.0, 0.0, 2.0, 2.0)));
        // Touches itself at (1, 0), without passing through.
        let touching = points(&[
            [0.0, 0.0],
            [1.0, 0.0],
            [2.0, 0.0],
            [2.0, 2.0],
            [1.0, 0.0],
            [0.0, 2.0],
        ]);
        assert!(!polyline_crosses_itself(&touching));
        assert!(!polyline_crosses_itself(&[]));
    }

    #[test]
    fn a_loop_is_clipped_by_a_convex_one_either_way_round() {
        let subject = Loop2::polygon(&square(0.0, 0.0, 4.0, 1.0));
        let opening = square(3.0, -1.0, 5.0, 2.0);
        for opening in [opening.clone(), reversed(opening)] {
            let kept = clip_by_convex(&subject, &Loop2::polygon(&opening)).unwrap();
            assert_eq!(kept.len(), 1);
            assert!((kept[0].signed_area() - 1.0).abs() < 1e-9, "{kept:?}");
        }
        let notch = points(&[[3.0, -1.0], [5.0, -1.0], [5.0, 2.0], [4.0, 0.5], [3.0, 2.0]]);
        assert!(clip_by_convex(&subject, &Loop2::polygon(&notch)).is_none());
        let far = Loop2::polygon(&square(6.0, 0.0, 7.0, 1.0));
        assert!(clip_by_convex(&subject, &far).unwrap().is_empty());
        assert!(clip_by_convex(&subject, &Loop2 { segs: Vec::new() }).is_none());
    }

    #[test]
    fn a_convex_loop_covers_what_lies_in_it_or_on_it() {
        let inner = square(0.0, 0.0, 2.0, 1.0);
        for same in [inner.clone(), reversed(inner.clone())] {
            assert!(covered_by_convex(&inner, &Loop2::polygon(&same), 1e-6));
        }
        let short = Loop2::polygon(&square(0.0, 0.0, 1.9, 1.0));
        assert!(!covered_by_convex(&inner, &short, 1e-6));
        assert!(covered_by_convex(&inner, &short, 0.11));
        let notch = points(&[
            [-1.0, -1.0],
            [3.0, -1.0],
            [3.0, 2.0],
            [1.0, 0.5],
            [-1.0, 2.0],
        ]);
        assert!(!covered_by_convex(&inner, &Loop2::polygon(&notch), 1e-6));
    }
}
