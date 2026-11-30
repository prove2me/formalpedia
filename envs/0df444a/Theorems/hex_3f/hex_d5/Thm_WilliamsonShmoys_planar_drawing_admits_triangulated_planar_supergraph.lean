-- Prove2me | Theorems.hex_3f.hex_d5.Thm_WilliamsonShmoys_planar_drawing_admits_triangulated_planar_supergraph
-- name    : WilliamsonShmoys.planar_drawing_admits_triangulated_planar_supergraph
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-28T07:24:58.570017+00:00
-- url     : https://prove2.me/theorems/3fd5c2a8-256c-41a0-b4d0-991504f7533e
-- title:
--   A drawable graph admits a triangulated drawable supergraph
-- statement:
--   Every drawable simple graph on at least three vertices is contained in a drawable simple graph on the same vertex type that admits triangular sphere-face data.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Definitions.hex_70.hex_ab.Def_WilliamsonShmoys_PlanarTriangulationEulerData

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_admits_triangulated_planar_supergraph
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V,
      L ≤ H ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      Nonempty (WilliamsonShmoys.TriangulatedSphereFaceData H) := by sorry
