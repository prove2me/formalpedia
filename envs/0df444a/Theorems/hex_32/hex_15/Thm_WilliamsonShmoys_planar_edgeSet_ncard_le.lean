-- Prove2me | Theorems.hex_32.hex_15.Thm_WilliamsonShmoys_planar_edgeSet_ncard_le
-- name    : WilliamsonShmoys.planar_edgeSet_ncard_le
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T12:04:10.930662+00:00
-- url     : https://prove2.me/theorems/3215bf73-2bb0-494f-be7f-83f41ecfa990
-- title:
--   Planar edge count upper bound
-- statement:
--   A connected planar simple graph with at least three vertices has at most 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_edgeSet_ncard_le
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hconn : L.Connected) :
    L.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
