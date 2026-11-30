-- Prove2me | Theorems.hex_30.hex_82.Thm_WilliamsonShmoys_maximal_drawable_graph_edge_count__p2m_8c6a7d59_3d50_48bd_989b_b7738f5488ee_a3
-- name    : WilliamsonShmoys.maximal_drawable_graph_edge_count__p2m_8c6a7d59_3d50_48bd_989b_b7738f5488ee_a3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T21:24:33.374783+00:00
-- url     : https://prove2.me/theorems/30825c49-c1ed-4d16-b870-dd4c24d4c0d7
-- title:
--   The edge count of a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable supergraphs on those vertices has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_drawable_graph_edge_count__p2m_8c6a7d59_3d50_48bd_989b_b7738f5488ee_a3
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : HasPlanarDrawingOn M)
    (hCard : 3 ≤ Fintype.card V)
    (hmax : ∀ N : SimpleGraph V, M.edgeSet ⊆ N.edgeSet →
      HasPlanarDrawingOn N → N = M) :
    M.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
