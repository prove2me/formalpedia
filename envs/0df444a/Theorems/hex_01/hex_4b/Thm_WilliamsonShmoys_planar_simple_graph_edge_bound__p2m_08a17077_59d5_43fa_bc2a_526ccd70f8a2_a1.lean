-- Prove2me | Theorems.hex_01.hex_4b.Thm_WilliamsonShmoys_planar_simple_graph_edge_bound__p2m_08a17077_59d5_43fa_bc2a_526ccd70f8a2_a1
-- name    : WilliamsonShmoys.planar_simple_graph_edge_bound__p2m_08a17077_59d5_43fa_bc2a_526ccd70f8a2_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T10:28:35.071105+00:00
-- url     : https://prove2.me/theorems/014b5904-580f-46f1-bfdb-710877e74ec0
-- title:
--   Planar simple graph edge bound
-- statement:
--   A drawable simple graph on at least three vertices has at most 3n − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_simple_graph_edge_bound__p2m_08a17077_59d5_43fa_bc2a_526ccd70f8a2_a1 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hH : HasPlanarDrawingOn H) : H.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
