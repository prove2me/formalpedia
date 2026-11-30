-- Prove2me | Theorems.hex_2d.hex_95.Thm_WilliamsonShmoys_planar_edge_count_lower_bound_of_maximality
-- name    : WilliamsonShmoys.planar_edge_count_lower_bound_of_maximality
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T03:39:59.463218+00:00
-- url     : https://prove2.me/theorems/2d95d198-ad0a-4a07-bf2e-3861f54d4633
-- title:
--   Maximal drawable graphs attain the planar edge bound
-- statement:
--   A drawable finite simple graph on at least three vertices that is maximal among drawable supergraphs on the same vertex type has at least 3|V|−6 edges. A proof route is to join distinct components by drawable edges, then add drawable diagonals until every face is triangular; maximality forces the resulting graph to have the same edge set as H. Euler's formula then gives the lower bound. The three-vertex case is covered because maximality forces all three edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_count_lower_bound_of_maximality
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hMax : ∀ K : SimpleGraph V, H ≤ K →
      WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H)
    (hCard : 3 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ H.edgeSet.ncard + 6 := by sorry
