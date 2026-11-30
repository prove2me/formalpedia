-- Prove2me | Theorems.hex_1e.hex_27.Thm_WilliamsonShmoys_planar_connected_euler_edge_bound
-- name    : WilliamsonShmoys.planar_connected_euler_edge_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T00:46:54.169227+00:00
-- url     : https://prove2.me/theorems/1e271f9a-fdb9-4ed6-a35f-2fab15afe333
-- title:
--   Euler edge bound for a connected planar simple graph
-- statement:
--   A connected finite simple graph with at least three vertices and a crossing-free drawing has at most three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_connected_euler_edge_bound
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hconn : G.Connected)
    (hcard : 3 <= Fintype.card V) :
    G.edgeSet.ncard + 6 <= 3 * Fintype.card V := by sorry
