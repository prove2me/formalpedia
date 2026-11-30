-- Prove2me | Theorems.hex_34.hex_ac.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound_for_maximal_planar_edge_count_euler_v2
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound_for_maximal_planar_edge_count_euler_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T18:12:17.793662+00:00
-- url     : https://prove2.me/theorems/34ac9e42-827b-4fa2-b86c-224df437dc13
-- title:
--   Lower edge bound for a maximal planar graph
-- statement:
--   A graph maximal under drawable supergraph inclusion on the same finite vertex set, with at least three vertices, has at least 3n − 6 edges. Augment its drawing to a triangulation and apply maximality and Euler’s formula.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound_for_maximal_planar_edge_count_euler_v2 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hH : WilliamsonShmoys.HasPlanarDrawingOn H) (hmax : ∀ K : SimpleGraph V, H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H) (hCard : 3 ≤ Fintype.card V) : 3 * Fintype.card V ≤ H.edgeSet.ncard + 6 := by sorry
