-- Prove2me | solution 1 for GaussianSobolev.stdMollifier_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:06.836144+00:00
-- url     : https://prove2.me/submissions/8feefdc0-1ef0-4434-9712-53f5e5b57cf5

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_bc.hex_39.Thm_GaussianSobolev_stdMollifierKernel_le_one
import Theorems.hex_53.hex_5b.Thm_GaussianSobolev_stdMollifierConst_nonneg
import Theorems.hex_94.hex_4f.Thm_GaussianSobolev_stdMollifier_nonneg
import Theorems.hex_58.hex_04.Thm_GaussianSobolev_stdMollifier_eq_zero_outside
import Theorems.hex_fe.hex_3b.Thm_GaussianSobolev_stdMollifier_measurable

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : Integrable stdMollifier := by
  have h : IntegrableOn stdMollifier (Set.Ioo (-1) 1) := by
    refine IntegrableOn.of_bound ?_ ?_ stdMollifierConst ?_
    · rw [Real.volume_Ioo]; simp
    · exact stdMollifier_measurable.aestronglyMeasurable.restrict
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (stdMollifier_nonneg x)]
      unfold stdMollifier
      calc stdMollifierConst * stdMollifierKernel x
          ≤ stdMollifierConst * 1 := by
            apply mul_le_mul_of_nonneg_left (stdMollifierKernel_le_one x) stdMollifierConst_nonneg
        _ = stdMollifierConst := mul_one _
  have h_eq : stdMollifier = Set.indicator (Set.Ioo (-1) 1) stdMollifier := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [Set.indicator_apply, hx, ↓reduceIte]
    · simp only [Set.indicator_apply, hx, ↓reduceIte, stdMollifier_eq_zero_outside hx]
  rw [h_eq]
  exact IntegrableOn.integrable_indicator h measurableSet_Ioo
end GaussianSobolev
