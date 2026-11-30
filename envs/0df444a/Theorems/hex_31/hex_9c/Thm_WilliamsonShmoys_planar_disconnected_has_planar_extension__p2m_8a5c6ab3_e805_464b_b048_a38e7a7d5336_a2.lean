-- Prove2me | Theorems.hex_31.hex_9c.Thm_WilliamsonShmoys_planar_disconnected_has_planar_extension__p2m_8a5c6ab3_e805_464b_b048_a38e7a7d5336_a2
-- name    : WilliamsonShmoys.planar_disconnected_has_planar_extension__p2m_8a5c6ab3_e805_464b_b048_a38e7a7d5336_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:54:29.753074+00:00
-- url     : https://prove2.me/theorems/319c6fe2-72dc-4179-bbfd-8ad17647c43d
-- title:
--   A disconnected planar graph with at least three vertices has a strict planar extension
-- statement:
--   A disconnected graph on a finite linearly ordered vertex type with at least three vertices and a crossing-free drawing admits a crossing-free drawing on the same vertices after adding an edge.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys

theorem WilliamsonShmoys.planar_disconnected_has_planar_extension__p2m_8a5c6ab3_e805_464b_b048_a38e7a7d5336_a2
    {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V) (hH : HasPlanarDrawingOn H)
    (hdisc : ¬ H.Connected) :
    ∃ G : SimpleGraph V, H ≤ G ∧ HasPlanarDrawingOn G ∧ ¬ G ≤ H := by
  sorry
