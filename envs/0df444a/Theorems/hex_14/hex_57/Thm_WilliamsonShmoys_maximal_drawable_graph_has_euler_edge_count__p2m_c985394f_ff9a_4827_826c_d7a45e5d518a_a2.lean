-- Prove2me | Theorems.hex_14.hex_57.Thm_WilliamsonShmoys_maximal_drawable_graph_has_euler_edge_count__p2m_c985394f_ff9a_4827_826c_d7a45e5d518a_a2
-- name    : WilliamsonShmoys.maximal_drawable_graph_has_euler_edge_count__p2m_c985394f_ff9a_4827_826c_d7a45e5d518a_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T15:23:09.079333+00:00
-- url     : https://prove2.me/theorems/1457b1f6-ab39-4e2c-8649-eee2274adac4
-- title:
--   Euler edge count for a maximal drawable graph
-- statement:
--   A drawable graph on at least three vertices that has no strictly larger drawable supergraph on the same vertices has exactly three times the number of vertices minus six edges. The independent proof route is to show maximality forces a triangulation and apply Euler’s formula, preserving the three-vertex lower bound.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_graph_has_euler_edge_count__p2m_c985394f_ff9a_4827_826c_d7a45e5d518a_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (hcard : 3 <= Fintype.card V)
    (hdraw : HasPlanarDrawingOn N)
    (hmax : forall H : SimpleGraph V,
      (forall u v, N.Adj u v -> H.Adj u v) ->
      HasPlanarDrawingOn H -> H = N) :
    letI : forall H : SimpleGraph V, DecidableRel H.Adj := fun H => Classical.decRel H.Adj
    3 * Fintype.card V - 6 = N.edgeFinset.card := by sorry
