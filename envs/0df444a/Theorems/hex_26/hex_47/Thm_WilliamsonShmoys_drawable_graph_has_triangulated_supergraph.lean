-- Prove2me | Theorems.hex_26.hex_47.Thm_WilliamsonShmoys_drawable_graph_has_triangulated_supergraph
-- name    : WilliamsonShmoys.drawable_graph_has_triangulated_supergraph
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T01:21:37.238788+00:00
-- url     : https://prove2.me/theorems/26473918-9f1f-4bfe-8aee-383de3c4420c
-- title:
--   A drawable graph extends to one with the triangulation edge count
-- statement:
--   Every drawable simple graph on a finite ordered vertex set of size at least three has a drawable supergraph on the same vertex set with exactly 3|V|−6 edges. The statement allows M itself to be any drawable graph, including disconnected graphs and graphs with no edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.drawable_graph_has_triangulated_supergraph
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hMdraw : HasPlanarDrawingOn M)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ N : SimpleGraph V, M ≤ N ∧ HasPlanarDrawingOn N ∧
      N.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
