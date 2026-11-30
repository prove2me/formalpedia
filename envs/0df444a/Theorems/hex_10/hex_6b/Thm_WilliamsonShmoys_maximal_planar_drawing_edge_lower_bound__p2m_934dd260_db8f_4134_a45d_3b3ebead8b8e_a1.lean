-- Prove2me | Theorems.hex_10.hex_6b.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_lower_bound__p2m_934dd260_db8f_4134_a45d_3b3ebead8b8e_a1
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_lower_bound__p2m_934dd260_db8f_4134_a45d_3b3ebead8b8e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:08:47.872324+00:00
-- url     : https://prove2.me/theorems/106b6c5d-3b21-4a4a-a816-9add1b924776
-- title:
--   Maximal planar drawing edge lower bound
-- statement:
--   A connected drawable graph on at least three vertices that is maximal among drawable supergraphs on the same vertex type has at least 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_edge_lower_bound__p2m_934dd260_db8f_4134_a45d_3b3ebead8b8e_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hconn : K.Connected)
    (hK : HasPlanarDrawingOn K)
    (hcard : 3 ≤ Fintype.card V) :
    letI : ∀ G : SimpleGraph V, DecidableRel G.Adj :=
      fun G => Classical.decRel G.Adj
    (∀ G : SimpleGraph V, K.edgeFinset ⊆ G.edgeFinset →
      HasPlanarDrawingOn G → G = K) →
      3 * Fintype.card V - 6 ≤ K.edgeFinset.card := by sorry
