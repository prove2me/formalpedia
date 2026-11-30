-- Prove2me | Theorems.hex_29.hex_46.Thm_WilliamsonShmoys_planar_drawing_euler_edge_bound
-- name    : WilliamsonShmoys.planar_drawing_euler_edge_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:47:40.998658+00:00
-- url     : https://prove2.me/theorems/2946150b-affd-4f37-b22a-1908174658e6
-- title:
--   Euler edge bound for a planar drawing
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_drawing_euler_edge_bound
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K) :
    K.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
  sorry
