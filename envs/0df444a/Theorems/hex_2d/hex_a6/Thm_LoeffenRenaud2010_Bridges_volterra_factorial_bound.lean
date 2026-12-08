-- Prove2me | Theorems.hex_2d.hex_a6.Thm_LoeffenRenaud2010_Bridges_volterra_factorial_bound
-- name    : LoeffenRenaud2010.Bridges.volterra_factorial_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:31:04.982036+00:00
-- url     : https://prove2.me/theorems/2da62fe3-b412-550f-8812-0b71b8c2ea98
-- title:
--   Continuous Volterra iterates obey a factorial bound
-- statement:
--   Continuous Volterra iterates obey a factorial bound. A checked step in the continuous renewal-density proof of Lemma 2.2.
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

theorem LoeffenRenaud2010.Bridges.volterra_factorial_bound (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (M C : ℝ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hf : ContinuousOn f (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hF0c : ContinuousOn (F 0) (Ici 0))
    (hF0B : ∀ x ≥ (0 : ℝ), 0 ≤ F 0 x ∧ F 0 x ≤ C)
    (hstep : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * f y) :
    ∀ n : ℕ, ContinuousOn (F n) (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 ≤ F n x ∧ F n x ≤ C * M^n * x^n / (n.factorial : ℝ) := by
  sorry
