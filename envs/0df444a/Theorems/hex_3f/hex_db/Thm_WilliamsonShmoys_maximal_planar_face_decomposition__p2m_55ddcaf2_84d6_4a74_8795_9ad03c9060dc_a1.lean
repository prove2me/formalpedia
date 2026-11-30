-- Prove2me | Theorems.hex_3f.hex_db.Thm_WilliamsonShmoys_maximal_planar_face_decomposition__p2m_55ddcaf2_84d6_4a74_8795_9ad03c9060dc_a1
-- name    : WilliamsonShmoys.maximal_planar_face_decomposition__p2m_55ddcaf2_84d6_4a74_8795_9ad03c9060dc_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T19:45:53.19199+00:00
-- url     : https://prove2.me/theorems/3fdb186f-984d-4498-b0e7-7fd2238c7ad7
-- title:
--   Euler and triangular-face equations for a maximal drawable graph
-- statement:
--   For a drawable simple graph on at least three vertices that is maximal among drawable supergraphs on the same vertex set, there is a face count satisfying Euler’s equation and the triangular face-edge incidence equation. Those equations imply the target edge count.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_face_decomposition__p2m_55ddcaf2_84d6_4a74_8795_9ad03c9060dc_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H)
    (hV : 3 ≤ Fintype.card V) :
    ∃ f : ℕ,
      Fintype.card V + f = H.edgeSet.ncard + 2 ∧
      3 * f = 2 * H.edgeSet.ncard := by sorry
