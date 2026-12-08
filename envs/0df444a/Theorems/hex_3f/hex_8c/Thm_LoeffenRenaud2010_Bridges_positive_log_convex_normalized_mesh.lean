-- Prove2me | Theorems.hex_3f.hex_8c.Thm_LoeffenRenaud2010_Bridges_positive_log_convex_normalized_mesh
-- name    : LoeffenRenaud2010.Bridges.positive_log_convex_normalized_mesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:31:49.377813+00:00
-- url     : https://prove2.me/theorems/3f8c01c4-dfc8-5d5b-b945-ab4960dd3a0d
-- title:
--   The normalized renewal mesh is positive and log-convex
-- statement:
--   The normalized renewal mesh is positive and log-convex. A checked step in the continuous renewal-density proof of Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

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

theorem LoeffenRenaud2010.Bridges.positive_log_convex_normalized_mesh (f : ℝ → ℝ)
    (hf : ∀ x > 0, 0 < f x) (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hDiscrete : ∀ (a u : ℕ → ℝ), a 0 = 0 → LoeffenRenaud2010.LogConvexSeq a 1 →
      u 0 = 1 → (∀ n : ℕ, 0 < n → u n = ∑ k ∈ Finset.Icc 1 n, u (n-k)*a k) →
      LoeffenRenaud2010.LogConvexSeq u 0)
    (h : ℝ) (hh : 0 < h) :
    ∃ v : ℕ → ℝ,
      (∀ j : ℕ, 0 < j → v j = f (j*h) + h *
        ∑ i ∈ Finset.Ico 1 j, f (i*h) * v (j-i)) ∧
      (∀ j : ℕ, 0 < j → 0 < v j) ∧
      (∀ j : ℕ, 0 < j → (v (j+1))^2 ≤ v j * v (j+2)) := by
  sorry
