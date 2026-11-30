-- Prove2me | Theorems.hex_2f.hex_37.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_lower_bound_41b75d1a
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_lower_bound_41b75d1a
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-26T14:49:59.012732+00:00
-- url     : https://prove2.me/theorems/2f3739b2-8ebc-4796-ac3f-f85fb14cde9d
-- title:
--   Maximal planar drawing reaches the Euler bound
-- statement:
--   For a drawable graph on at least three vertices, maximality among drawable supergraphs on the same vertex type gives the matching lower bound. A proof route is to show that maximality forces connectedness and rules out faces that can be subdivided by a noncrossing edge; the resulting triangulation and Euler's formula yield the inequality. This isolates the maximality-to-triangulation argument, which remains the main topological obligation.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_edge_lower_bound_41b75d1a
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hM : HasPlanarDrawingOn M)
    (hmax : ∀ N : SimpleGraph V,
      M ≤ N → HasPlanarDrawingOn N → N ≤ M) :
    3 * Fintype.card V ≤ M.edgeSet.ncard + 6 := by sorry
