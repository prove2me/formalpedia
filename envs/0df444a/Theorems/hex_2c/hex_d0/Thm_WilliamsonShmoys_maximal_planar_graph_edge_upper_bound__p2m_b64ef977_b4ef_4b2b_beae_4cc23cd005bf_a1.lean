-- Prove2me | Theorems.hex_2c.hex_d0.Thm_WilliamsonShmoys_maximal_planar_graph_edge_upper_bound__p2m_b64ef977_b4ef_4b2b_beae_4cc23cd005bf_a1
-- name    : WilliamsonShmoys.maximal_planar_graph_edge_upper_bound__p2m_b64ef977_b4ef_4b2b_beae_4cc23cd005bf_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T16:36:14.379217+00:00
-- url     : https://prove2.me/theorems/2cd0a648-3850-4669-bbb5-b62598f0c8b2
-- title:
--   Planar edge-count upper bound
-- statement:
--   A graph with the specified crossing-free drawing on at least three vertices has at most three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_graph_edge_upper_bound__p2m_b64ef977_b4ef_4b2b_beae_4cc23cd005bf_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (J : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hplanar : HasPlanarDrawingOn J) :
    J.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
