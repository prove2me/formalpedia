-- Prove2me | Theorems.hex_1a.hex_3f.Thm_WilliamsonShmoys_planar_drawing_maximal_extension_connected__p2m_ea761ab7_f54e_41d1_973a_d18cf519585a_a1
-- name    : WilliamsonShmoys.planar_drawing_maximal_extension_connected__p2m_ea761ab7_f54e_41d1_973a_d18cf519585a_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T12:40:36.616963+00:00
-- url     : https://prove2.me/theorems/1a3fa5c0-9591-452f-a68f-799eb6d63bf3
-- title:
--   Maximal drawable extension preserving connectivity
-- statement:
--   Every connected drawable finite graph has a connected drawable supergraph on the same vertices that is maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_maximal_extension_connected__p2m_ea761ab7_f54e_41d1_973a_d18cf519585a_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hconn : H.Connected) :
    ∃ K : SimpleGraph V,
      H.edgeSet ⊆ K.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      K.Connected ∧
      ∀ M : SimpleGraph V,
        K.edgeSet ⊆ M.edgeSet →
        WilliamsonShmoys.HasPlanarDrawingOn M →
        M.edgeSet ⊆ K.edgeSet := by sorry
