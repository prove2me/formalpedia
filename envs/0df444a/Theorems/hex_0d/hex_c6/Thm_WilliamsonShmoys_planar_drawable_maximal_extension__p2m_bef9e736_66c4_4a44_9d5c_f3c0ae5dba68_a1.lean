-- Prove2me | Theorems.hex_0d.hex_c6.Thm_WilliamsonShmoys_planar_drawable_maximal_extension__p2m_bef9e736_66c4_4a44_9d5c_f3c0ae5dba68_a1
-- name    : WilliamsonShmoys.planar_drawable_maximal_extension__p2m_bef9e736_66c4_4a44_9d5c_f3c0ae5dba68_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T06:39:42.900602+00:00
-- url     : https://prove2.me/theorems/0dc63ffe-eb12-43d3-b19a-8bd5d0ae7922
-- title:
--   Finite maximal drawable extension
-- statement:
--   Every drawable simple graph on a finite ordered vertex type has an inclusion-maximal drawable supergraph on the same vertices, with at least as many edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawable_maximal_extension__p2m_bef9e736_66c4_4a44_9d5c_f3c0ae5dba68_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (hN : HasPlanarDrawingOn N) :
    (letI : DecidableRel N.Adj := Classical.decRel N.Adj;
      ∃ H : SimpleGraph V,
        (letI : DecidableRel H.Adj := Classical.decRel H.Adj;
          N ≤ H ∧ HasPlanarDrawingOn H ∧
          N.edgeFinset.card ≤ H.edgeFinset.card ∧
          ∀ K : SimpleGraph V, H ≤ K → HasPlanarDrawingOn K → K ≤ H)) := by sorry
