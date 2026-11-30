-- Prove2me | Theorems.hex_21.hex_75.Thm_WilliamsonShmoys_planar_edge_count_bound_for_arbitrary_drawing_20261027_caef8af6
-- name    : WilliamsonShmoys.planar_edge_count_bound_for_arbitrary_drawing_20261027_caef8af6
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T21:29:33.79945+00:00
-- url     : https://prove2.me/theorems/217590a9-d775-4ce0-a60c-7b23e23c50a5
-- title:
--   Euler edge bound for a planar drawing
-- statement:
--   A simple graph with a crossing-free drawing and at least three vertices has at most 3n − 6 edges, including when the graph is disconnected.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_count_bound_for_arbitrary_drawing_20261027_caef8af6
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn H) :
    H.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
