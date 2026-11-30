-- Prove2me | Theorems.hex_34.hex_1f.Thm_WilliamsonShmoys_maximalPlanarDrawingOn_edge_count__p2m_6162c346_56e0_4291_a049_fac9204b7241_a1
-- name    : WilliamsonShmoys.maximalPlanarDrawingOn_edge_count__p2m_6162c346_56e0_4291_a049_fac9204b7241_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T17:00:43.776596+00:00
-- url     : https://prove2.me/theorems/341f0f70-acb5-465d-8404-ec7db43234c5
-- title:
--   Edge count of a maximal planar drawing
-- statement:
--   A drawable simple graph on at least three finite ordered vertices that is maximal among drawable supergraphs on the same vertex type has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.maximalPlanarDrawingOn_edge_count__p2m_6162c346_56e0_4291_a049_fac9204b7241_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hCard : 3 <= Fintype.card V)
    (hmax : forall L : SimpleGraph V, K <= L -> WilliamsonShmoys.HasPlanarDrawingOn L -> L <= K) :
    K.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
