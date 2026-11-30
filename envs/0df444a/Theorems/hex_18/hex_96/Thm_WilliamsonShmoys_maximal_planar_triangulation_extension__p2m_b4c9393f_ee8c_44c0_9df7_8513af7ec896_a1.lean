-- Prove2me | Theorems.hex_18.hex_96.Thm_WilliamsonShmoys_maximal_planar_triangulation_extension__p2m_b4c9393f_ee8c_44c0_9df7_8513af7ec896_a1
-- name    : WilliamsonShmoys.maximal_planar_triangulation_extension__p2m_b4c9393f_ee8c_44c0_9df7_8513af7ec896_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T08:22:28.669118+00:00
-- url     : https://prove2.me/theorems/18964b7c-c181-43c8-b19b-00116e3fbbcb
-- title:
--   Extend a drawable graph to a maximal planar edge count
-- statement:
--   Every crossing-free drawing on a finite linearly ordered vertex type with at least three vertices extends, on the same vertex set, to a crossing-free drawing whose graph has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_triangulation_extension__p2m_b4c9393f_ee8c_44c0_9df7_8513af7ec896_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj),
      H.edgeFinset ⊆ K.edgeFinset ∧
      HasPlanarDrawingOn K ∧
      K.edgeFinset.card = 3 * Fintype.card V - 6 := by sorry
