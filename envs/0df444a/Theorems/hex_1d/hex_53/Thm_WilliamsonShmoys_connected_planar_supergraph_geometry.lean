-- Prove2me | Theorems.hex_1d.hex_53.Thm_WilliamsonShmoys_connected_planar_supergraph_geometry
-- name    : WilliamsonShmoys.connected_planar_supergraph_geometry
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T00:23:34.980677+00:00
-- url     : https://prove2.me/theorems/1d530a49-676d-4030-b34d-e1b408364675
-- title:
--   Connected planar supergraph geometry
-- statement:
--   Every finite graph with the supplied planar drawing and at least three vertices has a connected planar supergraph on the same vertices. This isolates the geometric component-joining argument from edge counting.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

theorem WilliamsonShmoys.connected_planar_supergraph_geometry
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L) :
    ∃ H : SimpleGraph V,
      (∀ u v, L.Adj u v → H.Adj u v) ∧
      H.Connected ∧
      WilliamsonShmoys.HasPlanarDrawingOn H := by sorry
