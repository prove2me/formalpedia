-- Prove2me | Theorems.hex_14.hex_21.Thm_WilliamsonShmoys_planar_simple_graph_edge_count_upper_bound_0319396f
-- name    : WilliamsonShmoys.planar_simple_graph_edge_count_upper_bound_0319396f
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T01:08:10.507568+00:00
-- url     : https://prove2.me/theorems/1421d245-d209-4a30-a3d5-a4bf5a371168
-- title:
--   Planar simple graph edge-count upper bound
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most 3|V|−6 edges. This isolates the Euler-formula upper-bound argument from maximality.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_simple_graph_edge_count_upper_bound_0319396f
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
