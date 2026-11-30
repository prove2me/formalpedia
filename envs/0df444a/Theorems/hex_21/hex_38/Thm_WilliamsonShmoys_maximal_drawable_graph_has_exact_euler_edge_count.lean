-- Prove2me | Theorems.hex_21.hex_38.Thm_WilliamsonShmoys_maximal_drawable_graph_has_exact_euler_edge_count
-- name    : WilliamsonShmoys.maximal_drawable_graph_has_exact_euler_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T02:32:55.475341+00:00
-- url     : https://prove2.me/theorems/2138cef4-5572-4c93-aec0-4104f419c27b
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that admits no drawable edge-supergraph on the same vertex set has exactly three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_graph_has_exact_euler_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V, K.edgeSet ⊆ L.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn L → L.edgeSet ⊆ K.edgeSet) :
    3 * Fintype.card V = K.edgeSet.ncard + 6 := by sorry
