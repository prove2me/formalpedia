-- Prove2me | Theorems.hex_1d.hex_31.Thm_WilliamsonShmoys_maximal_planar_edge_count_eq__p2m_3ab951ac_7c5a_45ca_9684_f3fed84a5e33_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count_eq__p2m_3ab951ac_7c5a_45ca_9684_f3fed84a5e33_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T07:49:07.560219+00:00
-- url     : https://prove2.me/theorems/1d31a56b-8574-4be9-a710-fc2e7a582d14
-- title:
--   Exact edge count of a maximal planar graph
-- statement:
--   Every inclusion-maximal simple graph with a crossing-free drawing on at least three vertices has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count_eq__p2m_3ab951ac_7c5a_45ca_9684_f3fed84a5e33_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hK : HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V, K ≤ L → HasPlanarDrawingOn L → L ≤ K) :
    K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
