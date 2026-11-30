-- Prove2me | Theorems.hex_35.hex_2a.Thm_WilliamsonShmoys_planar_drawing_maximal_extension__p2m_b707ad4a_77a6_470e_9bb1_a016cbfcb978_a1
-- name    : WilliamsonShmoys.planar_drawing_maximal_extension__p2m_b707ad4a_77a6_470e_9bb1_a016cbfcb978_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:57:33.087332+00:00
-- url     : https://prove2.me/theorems/352a55cd-67f1-49ca-86e0-bda2ff26bfd0
-- title:
--   Existence of a maximal planar supergraph on the same vertices
-- statement:
--   Every drawable finite simple graph has a drawable supergraph on the same vertices that is inclusion-maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_maximal_extension__p2m_b707ad4a_77a6_470e_9bb1_a016cbfcb978_a1 {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (hG : HasPlanarDrawingOn G) : ∃ K : SimpleGraph V, G.edgeSet ⊆ K.edgeSet ∧ HasPlanarDrawingOn K ∧ ∀ L : SimpleGraph V, K.edgeSet ⊆ L.edgeSet → HasPlanarDrawingOn L → L.edgeSet = K.edgeSet := by sorry
