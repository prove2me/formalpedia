-- Prove2me | Theorems.hex_29.hex_37.Thm_WilliamsonShmoys_planar_edge_count_upper_bound__p2m_03e1b202_06dc_4da5_bd81_d67a28c40fa1_a1
-- name    : WilliamsonShmoys.planar_edge_count_upper_bound__p2m_03e1b202_06dc_4da5_bd81_d67a28c40fa1_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:55:24.635572+00:00
-- url     : https://prove2.me/theorems/293782c6-00d7-4355-8c95-0afa44404fcb
-- title:
--   Edge bound for a finite planar drawing
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most 3n − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_count_upper_bound__p2m_03e1b202_06dc_4da5_bd81_d67a28c40fa1_a1 {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (hG : WilliamsonShmoys.HasPlanarDrawingOn G) (hV : 3 ≤ Fintype.card V) : G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
