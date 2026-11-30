-- Prove2me | Theorems.hex_0f.hex_b3.Thm_WilliamsonShmoys_planar_triangulation_supergraph_exact_edge_count__p2m_30506b39_3246_4bbb_be30_1654e491b341_a4
-- name    : WilliamsonShmoys.planar_triangulation_supergraph_exact_edge_count__p2m_30506b39_3246_4bbb_be30_1654e491b341_a4
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T07:44:53.216983+00:00
-- url     : https://prove2.me/theorems/0fb3eb1a-7dcf-4fa9-a911-841bd56bc763
-- title:
--   Exact edge count for a drawable supergraph completion
-- statement:
--   Every drawable finite simple graph on at least three vertices has a drawable supergraph on the same vertex set whose edge count is exactly three times the vertex count minus six, expressed without truncated subtraction.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_triangulation_supergraph_exact_edge_count__p2m_30506b39_3246_4bbb_be30_1654e491b341_a4
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hCard : 3 ≤ Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M) :
    ∃ N : SimpleGraph V,
      M ≤ N ∧ WilliamsonShmoys.HasPlanarDrawingOn N ∧
      M.edgeSet.ncard ≤ N.edgeSet.ncard ∧
      N.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
