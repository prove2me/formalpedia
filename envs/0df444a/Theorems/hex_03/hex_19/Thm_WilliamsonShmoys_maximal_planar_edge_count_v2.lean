-- Prove2me | Theorems.hex_03.hex_19.Thm_WilliamsonShmoys_maximal_planar_edge_count_v2
-- name    : WilliamsonShmoys.maximal_planar_edge_count_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T01:00:39.647108+00:00
-- url     : https://prove2.me/theorems/0319396f-4b97-4b9f-b338-ba4993762b43
-- title:
--   Edge count of a maximal planar graph
-- statement:
--   A finite simple graph on at least three vertices that is drawable in the plane and has no strictly larger drawable supergraph on the same vertices has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count_v2
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V, H ≤ K →
      WilliamsonShmoys.HasPlanarDrawingOn K → K = H)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
