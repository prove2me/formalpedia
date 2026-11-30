-- Prove2me | Theorems.hex_38.hex_61.Thm_WilliamsonShmoys_maximal_drawable_supergraph__p2m_6683070b_8f0f_4f85_989e_81cd2560323f_a1
-- name    : WilliamsonShmoys.maximal_drawable_supergraph__p2m_6683070b_8f0f_4f85_989e_81cd2560323f_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T21:52:40.358086+00:00
-- url     : https://prove2.me/theorems/38615c4f-1681-47eb-8cdb-2a8bd6310af4
-- title:
--   Existence of an inclusion-maximal drawable supergraph
-- statement:
--   Every drawable finite graph has a drawable supergraph on the same vertex set that is inclusion-maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_supergraph__p2m_6683070b_8f0f_4f85_989e_81cd2560323f_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M) :
    ∃ N : SimpleGraph V,
      M.edgeSet ⊆ N.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn N ∧
      ∀ K : SimpleGraph V,
        N.edgeSet ⊆ K.edgeSet →
        WilliamsonShmoys.HasPlanarDrawingOn K →
        K.edgeSet ⊆ N.edgeSet := by sorry
