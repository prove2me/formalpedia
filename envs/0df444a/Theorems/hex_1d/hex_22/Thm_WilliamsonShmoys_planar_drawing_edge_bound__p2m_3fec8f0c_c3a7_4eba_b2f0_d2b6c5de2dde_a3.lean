-- Prove2me | Theorems.hex_1d.hex_22.Thm_WilliamsonShmoys_planar_drawing_edge_bound__p2m_3fec8f0c_c3a7_4eba_b2f0_d2b6c5de2dde_a3
-- name    : WilliamsonShmoys.planar_drawing_edge_bound__p2m_3fec8f0c_c3a7_4eba_b2f0_d2b6c5de2dde_a3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T22:31:40.112343+00:00
-- url     : https://prove2.me/theorems/1d22aef8-d1b1-4abb-98bf-644e4b0c809c
-- title:
--   Edge bound for a finite simple planar drawing
-- statement:
--   A finite simple graph with at least three vertices and a drawing satisfying HasPlanarDrawingOn has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_edge_bound__p2m_3fec8f0c_c3a7_4eba_b2f0_d2b6c5de2dde_a3
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
