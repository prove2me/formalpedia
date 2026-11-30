-- Prove2me | Theorems.hex_10.hex_55.Thm_WilliamsonShmoys_planar_edge_count_upper_bound__p2m_5770b3e4_2ec8_40d1_b3e9_07b1ee561228_a1
-- name    : WilliamsonShmoys.planar_edge_count_upper_bound__p2m_5770b3e4_2ec8_40d1_b3e9_07b1ee561228_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:53:17.99466+00:00
-- url     : https://prove2.me/theorems/10555cd3-1e32-4780-a0c9-e859a324fd87
-- title:
--   Planar simple graph edge upper bound
-- statement:
--   Every finite simple graph with at least three vertices and a crossing-free drawing as defined by HasPlanarDrawingOn has at most 3|U|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_count_upper_bound__p2m_5770b3e4_2ec8_40d1_b3e9_07b1ee561228_a1
    {U : Type} [Fintype U] [LinearOrder U]
    (K : SimpleGraph U) (hcard : 3 ≤ Fintype.card U)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn K) :
    K.edgeSet.ncard ≤ 3 * Fintype.card U - 6 := by sorry
