-- Prove2me | Theorems.hex_11.hex_6a.Thm_WilliamsonShmoys_maximal_planar_graph_edge_count__p2m_2c3c6158_456c_482b_9c8f_03d7360d8952_a1
-- name    : WilliamsonShmoys.maximal_planar_graph_edge_count__p2m_2c3c6158_456c_482b_9c8f_03d7360d8952_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:27:21.239241+00:00
-- url     : https://prove2.me/theorems/116aa790-44aa-4b8f-ae9f-0f35011c7378
-- title:
--   Edge count of a maximal planar graph
-- statement:
--   A maximal planar simple graph on at least three vertices has exactly 3n−6 edges. Maximality forces a triangulation; the edge count follows from Euler’s formula and counting the sides of triangular faces.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_graph_edge_count__p2m_2c3c6158_456c_482b_9c8f_03d7360d8952_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hK : HasPlanarDrawingOn K)
    (hCard : 3 ≤ Fintype.card V)
    (hMax : ∀ L : SimpleGraph V, K ≤ L → HasPlanarDrawingOn L → L ≤ K) :
    K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
