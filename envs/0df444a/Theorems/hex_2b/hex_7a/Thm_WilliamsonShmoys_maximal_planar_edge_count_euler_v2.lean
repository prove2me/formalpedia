-- Prove2me | Theorems.hex_2b.hex_7a.Thm_WilliamsonShmoys_maximal_planar_edge_count_euler_v2
-- name    : WilliamsonShmoys.maximal_planar_edge_count_euler_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:40:13.113763+00:00
-- url     : https://prove2.me/theorems/2b7ae1bf-21c7-4dd8-9c49-23b95d507521
-- title:
--   Edge count of a maximal planar graph by Euler’s formula
-- statement:
--   A planar graph maximal under planar supergraph inclusion on its finite vertex type, with at least three vertices, has exactly 3n − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_euler_v2 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hH : WilliamsonShmoys.HasPlanarDrawingOn H) (hmax : ∀ K : SimpleGraph V, H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H) (hCard : 3 ≤ Fintype.card V) : H.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
