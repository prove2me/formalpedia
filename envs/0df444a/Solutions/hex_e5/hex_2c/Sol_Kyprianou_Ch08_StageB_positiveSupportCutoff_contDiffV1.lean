-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveSupportCutoff_contDiffV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:33:41.037782+00:00
-- url     : https://prove2.me/submissions/016cdbc8-0d00-4df8-a490-37cabe4ec9b7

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

theorem solution (η f : ℝ → ℝ) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (hη : ContDiff ℝ n η) (hηz : ∀ x < a, η x = 0)
    (hf : ContDiffOn ℝ n f (Ioi (0 : ℝ))) :
    ContDiff ℝ n (η * f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : 0 < x
  · exact hη.contDiffAt.mul ((isOpen_Ioi.contDiffOn_iff.mp hf) hx)
  · have hEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] η * f := by
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hx).trans_lt ha)] with y hy
      simp only [Pi.mul_apply, hηz y hy, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hEq.symm


