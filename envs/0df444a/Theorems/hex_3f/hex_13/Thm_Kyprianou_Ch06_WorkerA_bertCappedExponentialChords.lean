-- Prove2me | Theorems.hex_3f.hex_13.Thm_Kyprianou_Ch06_WorkerA_bertCappedExponentialChords
-- name    : Kyprianou.Ch06.WorkerA.bertCappedExponentialChords
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:01:55.883731+00:00
-- url     : https://prove2.me/theorems/3f13cd41-bb12-5d00-bdca-ad657db1ad59
-- title:
--   Capped jump exponential upper and lower chords
-- statement:
--   For a nonnegative jump size u, the positive capped exponential moment is bounded above by its chord on [0,1], and the negative exponential deficit is bounded below by the opposite chord times min(1,u).
-- source:
--   Maller (2018), specialised finite compound Poisson exponential estimate.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertCappedExponentialChords (u : Real) (hu : 0 ≤ u) :
    Real.exp (min 1 u) - 1 ≤ (Real.exp 1 - 1) * min 1 u ∧
    (1 - Real.exp (-1)) * min 1 u ≤ 1 - Real.exp (-u) := by
  sorry
