-- Prove2me | Theorems.hex_20.hex_7a.Thm_WilliamsonShmoys_maximal_planar_graph_edge_count__p2m_f10915d7_3b63_441c_afee_bba7154a1b1e_a1
-- name    : WilliamsonShmoys.maximal_planar_graph_edge_count__p2m_f10915d7_3b63_441c_afee_bba7154a1b1e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:56:36.290383+00:00
-- url     : https://prove2.me/theorems/207a9eb6-cad3-49f0-8490-e053d02495d4
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable supergraphs on those vertices has exactly 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_graph_edge_count__p2m_f10915d7_3b63_441c_afee_bba7154a1b1e_a1 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn H) (hMax : ∀ M : SimpleGraph V, H.edgeSet ⊆ M.edgeSet → WilliamsonShmoys.HasPlanarDrawingOn M → H = M) (hV : 3 ≤ Fintype.card V) : H.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
