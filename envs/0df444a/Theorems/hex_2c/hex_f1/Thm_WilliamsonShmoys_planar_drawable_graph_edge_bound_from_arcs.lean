-- Prove2me | Theorems.hex_2c.hex_f1.Thm_WilliamsonShmoys_planar_drawable_graph_edge_bound_from_arcs
-- name    : WilliamsonShmoys.planar_drawable_graph_edge_bound_from_arcs
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T05:33:23.011469+00:00
-- url     : https://prove2.me/theorems/2cf12ae0-f716-4e80-a9d9-730e5bacfaa2
-- title:
--   Planar edge bound for arc drawings
-- statement:
--   A drawable simple graph on at least three vertices has at most 3|V|−6 edges. This supplies the upper bound for the parent’s chosen supergraph. The boundary case |V| = 3 allows all three edges. A proof route is Euler’s formula, with disconnected components handled by separate component bounds or by joining components through the outer face.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawable_graph_edge_bound_from_arcs
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M) :
    M.edgeSet.ncard <= 3 * Fintype.card V - 6 := by
  sorry
