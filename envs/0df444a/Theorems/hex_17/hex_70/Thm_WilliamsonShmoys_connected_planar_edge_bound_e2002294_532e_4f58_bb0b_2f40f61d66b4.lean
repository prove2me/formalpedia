-- Prove2me | Theorems.hex_17.hex_70.Thm_WilliamsonShmoys_connected_planar_edge_bound_e2002294_532e_4f58_bb0b_2f40f61d66b4
-- name    : WilliamsonShmoys.connected_planar_edge_bound_e2002294_532e_4f58_bb0b_2f40f61d66b4
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T16:57:55.729265+00:00
-- url     : https://prove2.me/theorems/1770f0d3-7ba6-4c26-9dfc-b5672704155a
-- title:
--   Edge bound for connected drawable graphs
-- statement:
--   A connected finite simple graph with a crossing-free drawing and at least three vertices has at most three times its number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.connected_planar_edge_bound_e2002294_532e_4f58_bb0b_2f40f61d66b4 {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hconn : K.Connected) (hdraw : WilliamsonShmoys.HasPlanarDrawingOn K) (hV : 3 ≤ Fintype.card V) : K.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
