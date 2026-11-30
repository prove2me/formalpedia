-- Prove2me | Theorems.hex_30.hex_03.Thm_WilliamsonShmoys_maximal_planar_edge_lower_bound__p2m_63ca304f_09ca_4fb0_945d_2eb65f783053_a2
-- name    : WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_63ca304f_09ca_4fb0_945d_2eb65f783053_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T01:24:24.894988+00:00
-- url     : https://prove2.me/theorems/3003f6fd-5536-41b8-8ede-329302ccc292
-- title:
--   Edge lower bound for maximal planar graphs
-- statement:
--   A drawable simple graph on at least three vertices that is maximal under edge inclusion among drawable graphs on those vertices has at least 3|V|−6 edges. This is the topological core: a proof must derive the needed facial structure from the given arc-based drawing predicate and apply Euler counting.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_63ca304f_09ca_4fb0_945d_2eb65f783053_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V,
      K.edgeSet ⊆ L.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn L →
      L.edgeSet ⊆ K.edgeSet)
    (hV : 3 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ K.edgeSet.ncard + 6 := by sorry
