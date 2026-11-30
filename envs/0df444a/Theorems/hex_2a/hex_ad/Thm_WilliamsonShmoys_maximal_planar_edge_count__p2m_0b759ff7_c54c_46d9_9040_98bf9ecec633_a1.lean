-- Prove2me | Theorems.hex_2a.hex_ad.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_0b759ff7_c54c_46d9_9040_98bf9ecec633_a1
-- name    : WilliamsonShmoys_maximal_planar_edge_count__p2m_0b759ff7_c54c_46d9_9040_98bf9ecec633_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:41:43.594404+00:00
-- url     : https://prove2.me/theorems/2aad9942-4caf-404d-a0f5-d5621274176b
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal under drawable edge extensions has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys_maximal_planar_edge_count__p2m_0b759ff7_c54c_46d9_9040_98bf9ecec633_a1 {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hmax : ∀ K : SimpleGraph V, H.edgeSet ⊆ K.edgeSet →
      HasPlanarDrawingOn K → K.edgeSet ⊆ H.edgeSet) :
    H.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
