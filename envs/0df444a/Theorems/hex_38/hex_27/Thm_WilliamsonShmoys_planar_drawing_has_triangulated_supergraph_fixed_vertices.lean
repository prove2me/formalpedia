-- Prove2me | Theorems.hex_38.hex_27.Thm_WilliamsonShmoys_planar_drawing_has_triangulated_supergraph_fixed_vertices
-- name    : WilliamsonShmoys.planar_drawing_has_triangulated_supergraph_fixed_vertices
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T20:32:24.932267+00:00
-- url     : https://prove2.me/theorems/38271ead-fcb7-486e-b3a1-3bd65c5883ef
-- title:
--   A planar drawing has a triangulated completion on the same vertices
-- statement:
--   Every drawable simple graph on a finite linearly ordered vertex type with at least three vertices is contained in a drawable graph on the same vertices having exactly 3|V|−6 edges. At the three-vertex boundary, the completion is the triangle.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_has_triangulated_supergraph_fixed_vertices
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ M : SimpleGraph V,
      N ≤ M ∧ WilliamsonShmoys.HasPlanarDrawingOn M ∧
      (M.edgeSet.ncard : Int) = 3 * (Fintype.card V : Int) - 6 := by sorry
