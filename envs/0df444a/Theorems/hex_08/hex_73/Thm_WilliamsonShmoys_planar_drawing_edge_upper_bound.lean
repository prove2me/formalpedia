-- Prove2me | Theorems.hex_08.hex_73.Thm_WilliamsonShmoys_planar_drawing_edge_upper_bound
-- name    : WilliamsonShmoys.planar_drawing_edge_upper_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-25T23:04:57.543381+00:00
-- url     : https://prove2.me/theorems/08734e0e-e934-4e00-88f7-baae193b054b
-- title:
--   Simple planar drawing edge bound
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most `3|V| - 6` edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_edge_upper_bound
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hV : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
