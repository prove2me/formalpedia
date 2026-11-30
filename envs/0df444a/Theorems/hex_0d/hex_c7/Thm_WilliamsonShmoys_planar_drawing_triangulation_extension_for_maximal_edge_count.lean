-- Prove2me | Theorems.hex_0d.hex_c7.Thm_WilliamsonShmoys_planar_drawing_triangulation_extension_for_maximal_edge_count
-- name    : WilliamsonShmoys.planar_drawing_triangulation_extension_for_maximal_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T21:52:11.022911+00:00
-- url     : https://prove2.me/theorems/0dc7a6c2-2b35-4d19-89ab-5b6cfe88dd60
-- title:
--   Extend a drawable graph to a triangulation-sized graph
-- statement:
--   Every drawable simple graph on at least three vertices is a subgraph of a drawable graph on the same vertices whose edge count is three times the number of vertices minus six.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_triangulation_extension_for_maximal_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (W : SimpleGraph V)
    (hCard : 3 ≤ Fintype.card V)
    (hWdraw : WilliamsonShmoys.HasPlanarDrawingOn W) :
    ∃ T : SimpleGraph V,
      W ≤ T ∧
      WilliamsonShmoys.HasPlanarDrawingOn T ∧
      T.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
