-- Prove2me | Theorems.hex_32.hex_d8.Thm_LoeffenRenaud2010_Bridges_discrete_volterra_stability
-- name    : LoeffenRenaud2010.Bridges.discrete_volterra_stability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:48:07.433338+00:00
-- url     : https://prove2.me/theorems/32d88543-3830-5162-aeff-129389e45a8f
-- title:
--   Stability of a bounded discrete Volterra recursion
-- statement:
--   Stability of a bounded discrete Volterra recursion. A checked step in the continuous renewal-density proof of Lemma 2.2.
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

theorem LoeffenRenaud2010.Bridges.discrete_volterra_stability (a v w : ℕ → ℝ) (k : ℕ → ℕ → ℝ)
    (h M δ : ℝ) (N : ℕ) (hh : 0 ≤ h) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hk : ∀ n < N, ∀ i < n, 0 ≤ k n i ∧ k n i ≤ M)
    (hv : ∀ n < N, v n = a n + h * ∑ i ∈ Finset.range n, k n i * v i)
    (hw : ∀ n < N, |w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i)| ≤ δ) :
    ∀ n < N, |v n - w n| ≤ δ * Real.exp ((n : ℝ)*h*M) := by
  sorry
