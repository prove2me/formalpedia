-- Prove2me | Theorems.hex_3e.hex_9e.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound__p2m_d113e12d_71ad_41a3_b6a2_eff564f35d28_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_d113e12d_71ad_41a3_b6a2_eff564f35d28_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:43:55.913+00:00
-- url     : https://prove2.me/theorems/3e9e8d1d-850d-47bc-8fcb-8ba9a27c268e
-- title:
--   Maximal planar graph edge lower bound
-- statement:
--   An edge-maximal drawable simple graph on at least three vertices has at least 3|V|−6 edges. A proof route is to extend a drawing to a triangulation using the same vertices; maximality implies the extension has the same edge set, and Euler’s formula counts its edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_d113e12d_71ad_41a3_b6a2_eff564f35d28_a1 {V : Type} [Fintype V] [LinearOrder V] (Q : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn Q) (hmax : ∀ R : SimpleGraph V, Q.edgeSet ⊆ R.edgeSet → WilliamsonShmoys.HasPlanarDrawingOn R → R.edgeSet = Q.edgeSet) : 3 * Fintype.card V - 6 ≤ Q.edgeSet.ncard := by sorry
