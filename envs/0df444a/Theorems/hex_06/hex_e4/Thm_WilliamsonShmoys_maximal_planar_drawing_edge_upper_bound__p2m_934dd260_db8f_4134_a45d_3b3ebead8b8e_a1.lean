-- Prove2me | Theorems.hex_06.hex_e4.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_upper_bound__p2m_934dd260_db8f_4134_a45d_3b3ebead8b8e_a1
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_upper_bound__p2m_934dd260_db8f_4134_a45d_3b3ebead8b8e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:08:43.34774+00:00
-- url     : https://prove2.me/theorems/06e45311-b4a8-47cf-99af-36dad6983f39
-- title:
--   Simple planar graph edge upper bound
-- statement:
--   Every graph with the supplied crossing-free drawing and at least three vertices has at most 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_edge_upper_bound__p2m_934dd260_db8f_4134_a45d_3b3ebead8b8e_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hK : HasPlanarDrawingOn K)
    (hcard : 3 ≤ Fintype.card V) :
    letI : ∀ G : SimpleGraph V, DecidableRel G.Adj :=
      fun G => Classical.decRel G.Adj
    K.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by sorry
