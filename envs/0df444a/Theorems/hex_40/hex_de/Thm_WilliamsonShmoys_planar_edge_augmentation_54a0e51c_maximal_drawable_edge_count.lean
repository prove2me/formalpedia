-- Prove2me | Theorems.hex_40.hex_de.Thm_WilliamsonShmoys_planar_edge_augmentation_54a0e51c_maximal_drawable_edge_count
-- name    : WilliamsonShmoys.planar_edge_augmentation_54a0e51c_maximal_drawable_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T13:47:38.157985+00:00
-- url     : https://prove2.me/theorems/40ded0e5-34ac-442a-8b1d-7117b45102fb
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal under drawable edge inclusion has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_augmentation_54a0e51c_maximal_drawable_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hmax : ∀ H : SimpleGraph V,
      G.edgeSet ⊆ H.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn H →
      H.edgeSet ⊆ G.edgeSet) :
    G.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
