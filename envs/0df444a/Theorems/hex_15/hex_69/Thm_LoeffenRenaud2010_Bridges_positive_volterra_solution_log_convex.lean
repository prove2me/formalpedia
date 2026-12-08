-- Prove2me | Theorems.hex_15.hex_69.Thm_LoeffenRenaud2010_Bridges_positive_volterra_solution_log_convex
-- name    : LoeffenRenaud2010.Bridges.positive_volterra_solution_log_convex
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:31:56.78774+00:00
-- url     : https://prove2.me/theorems/15698998-44b9-5066-9c71-a29990bff14a
-- title:
--   A positive continuous Volterra renewal density is log-convex
-- statement:
--   A positive continuous Volterra renewal density is log-convex. A checked step in the continuous renewal-density proof of Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem LoeffenRenaud2010.Bridges.positive_volterra_solution_log_convex (f z : ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ContinuousOn f (Ici 0)) (hz : ContinuousOn z (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hfP : ∀ x > 0, 0 < f x) (hzP : ∀ x > 0, 0 < z x)
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hZ : ∀ x ≥ (0 : ℝ), z x = f x + ∫ y in (0 : ℝ)..x, f y*z (x-y))
    (hDiscrete : ∀ (a u : ℕ → ℝ), a 0 = 0 → LoeffenRenaud2010.LogConvexSeq a 1 →
      u 0 = 1 → (∀ n : ℕ, 0 < n → u n = ∑ k ∈ Finset.Icc 1 n, u (n-k)*a k) →
      LoeffenRenaud2010.LogConvexSeq u 0) :
    LoeffenRenaud2010.LogConvex z := by
  sorry
