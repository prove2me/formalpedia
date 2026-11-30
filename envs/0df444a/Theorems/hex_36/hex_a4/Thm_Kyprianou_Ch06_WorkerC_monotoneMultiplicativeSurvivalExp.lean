-- Prove2me | Theorems.hex_36.hex_a4.Thm_Kyprianou_Ch06_WorkerC_monotoneMultiplicativeSurvivalExp
-- name    : Kyprianou.Ch06.WorkerC.monotoneMultiplicativeSurvivalExp
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:15:18.384941+00:00
-- url     : https://prove2.me/theorems/36a4ed6f-d7fe-5d40-96c6-65c89babb827
-- title:
--   Nontrivial monotone multiplicative survival laws are exponential
-- statement:
--   A decreasing multiplicative survival function taking values at most one and positive at some positive time has an exponential representation, with strictly positive rate exactly when survival drops below one.
-- source:
--   Kyprianou (2006), Theorem 6.10, exponential killing lifetime.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.monotoneMultiplicativeSurvivalExp (p : NNReal → ENNReal)
    (hBound : ∀ t, p t ≤ 1) (hAnti : Antitone p)
    (hMul : ∀ s t, p (s+t) = p s * p t)
    (hPos : ∃ t : NNReal, 0 < t ∧ 0 < p t) :
    ∃ q : Real, 0 ≤ q ∧ (∀ t : NNReal, p t =
      ENNReal.ofReal (Real.exp (-q*(t : Real)))) ∧
      ((∃ t, p t < 1) ↔ 0 < q) := by
  sorry
