-- Prove2me | Theorems.hex_20.hex_94.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_e657dedf_589f_4338_b1cf_3cbd004df18d_a1
-- name    : WilliamsonShmoys_maximal_planar_edge_count__p2m_e657dedf_589f_4338_b1cf_3cbd004df18d_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T01:01:15.697531+00:00
-- url     : https://prove2.me/theorems/2094dec4-72bc-4506-8cb1-28494e96e3ad
-- title:
--   Edge count of a maximal planar graph
-- statement:
--   A connected, edge-maximal finite simple planar graph with at least three vertices has exactly 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
open WilliamsonShmoys

theorem WilliamsonShmoys_maximal_planar_edge_count__p2m_e657dedf_589f_4338_b1cf_3cbd004df18d_a1
    {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V) (hconn : K.Connected)
    (hK : HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V, K ≤ L → HasPlanarDrawingOn L → L = K) :
    K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
