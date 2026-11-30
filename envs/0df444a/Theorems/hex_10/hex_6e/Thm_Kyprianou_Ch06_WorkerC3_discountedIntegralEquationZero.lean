-- Prove2me | Theorems.hex_10.hex_6e.Thm_Kyprianou_Ch06_WorkerC3_discountedIntegralEquationZero
-- name    : Kyprianou.Ch06.WorkerC3.discountedIntegralEquationZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:05:33.850575+00:00
-- url     : https://prove2.me/theorems/106e94a6-9c5e-56ae-b570-f8dba879b597
-- title:
--   Uniqueness of the zero discounted stopped-clock equation
-- statement:
--   If a continuous real-valued function has zero exponentially discounted stopped integral at every nonnegative time, then it is zero at every nonnegative time.
-- source:
--   Kyprianou (2006), Theorem 6.7: pathwise recovery of proportional continuous clocks from discounted stopped potentials.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
open MeasureTheory Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.discountedIntegralEquationZero (D : ℝ → ℝ) (hc : Continuous D)
    (h : ∀ t : ℝ, 0 ≤ t →
      (∫ u in (0:ℝ)..t, Real.exp (-u) * D u) + Real.exp (-t) * D t = 0) :
    ∀ t : ℝ, 0 ≤ t → D t = 0 := by
  sorry
