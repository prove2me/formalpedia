-- Prove2me | Theorems.hex_1d.hex_f8.Thm_WilliamsonShmoys_maximal_planar_supergraph_exists__p2m_5c3e2d4d_9b9a_4ad6_be37_e52a0ce51388_a1
-- name    : WilliamsonShmoys.maximal_planar_supergraph_exists__p2m_5c3e2d4d_9b9a_4ad6_be37_e52a0ce51388_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:21:09.795484+00:00
-- url     : https://prove2.me/theorems/1df87970-57df-486f-9fe9-1f5bd1c60a90
-- title:
--   Existence of a maximal drawable supergraph
-- statement:
--   Every drawable graph on a finite ordered vertex type has a drawable supergraph on the same vertices that is maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.maximal_planar_supergraph_exists__p2m_5c3e2d4d_9b9a_4ad6_be37_e52a0ce51388_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V) :
    ∃ J : SimpleGraph V,
      H ≤ J ∧
      WilliamsonShmoys.HasPlanarDrawingOn J ∧
      ∀ K : SimpleGraph V,
        J ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = J := by sorry
