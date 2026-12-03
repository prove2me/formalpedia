-- Prove2me | Theorems.hex_39.hex_ef.Thm_DiestelGraphTheory_polygonal_arc_local_segment
-- name    : DiestelGraphTheory.polygonal_arc_local_segment
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:24:14.859948+00:00
-- url     : https://prove2.me/theorems/39ef0571-7a31-5820-ae08-aab62bdc75f3
-- title:
--   A polygonal arc agrees with one straight segment near its endpoint
-- statement:
--   Let a polygonal arc have endpoint $o$. Some nondegenerate straight segment from $o$ is contained in the arc, and inside a sufficiently small ball about $o$ the arc agrees with that segment.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), §4.1, polygonal arcs, and Proposition 5.1.2, the local ordering of edges at a vertex. https://diestel-graph-theory.com/basic.html

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

namespace DiestelGraphTheory

theorem polygonal_arc_local_segment {A : Set (ℝ × ℝ)} {o y : ℝ × ℝ}
    (hA : IsArcBetween A o y) :
    ∃ b : ℝ × ℝ, b ≠ o ∧ segment ℝ o b ⊆ A ∧
      ∃ r : ℝ, 0 < r ∧ A ∩ Metric.ball o r = segment ℝ o b ∩ Metric.ball o r := by sorry

end DiestelGraphTheory
