-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.cutoffShiftCommutator_compactSupportV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:34:25.625183+00:00
-- url     : https://prove2.me/submissions/57f7b9a8-1321-4c2a-97b8-578b832ae736

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution
    (x₀ : ℝ) (hx₀ : 0 < x₀) (D : PositiveRegularityCutoffsV1 x₀)
    (H U : ℝ → ℝ) (hHz : ∀ t ≤ 0, H t = 0) :
    HasCompactSupport (shiftCommutatorV1 (D.β * H) D.χ U) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Icc (0 : ℝ) (9*x₀/2), isCompact_Icc, ?_⟩
  intro x hx
  have hxχ : D.χ x = 0 := by
    by_contra hc
    have h := D.χsupport x hc
    exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  unfold shiftCommutatorV1
  rw [show (fun t : ℝ => (D.β * H) t * (D.χ x - D.χ (x-t)) * U (x-t)) = (fun _ : ℝ => (0 : ℝ)) from ?_, integral_zero]
  funext t
  by_cases ht₀ : t ≤ 0
  · simp [Pi.mul_apply, hHz t ht₀]
  by_cases ht : t ≥ 3*x₀
  · simp [Pi.mul_apply, D.βsupport t ht]
  have hxt : (D.χ (x-t)) = 0 := by
    by_contra hc
    have h := D.χsupport (x-t) hc
    exact hx ⟨by linarith [h.1, lt_of_not_ge ht₀], by linarith [h.2, lt_of_not_ge ht]⟩
  simp [hxχ,hxt]

