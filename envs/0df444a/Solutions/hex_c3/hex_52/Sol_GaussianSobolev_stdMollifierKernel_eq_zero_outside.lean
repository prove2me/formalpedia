-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_eq_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:49.122719+00:00
-- url     : https://prove2.me/submissions/954aebbd-0b1f-4fe6-aaac-e5b04f2d7612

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

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    stdMollifierKernel x = 0 := by
  unfold stdMollifierKernel
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  have habs : ¬ |x| < 1 := by
    simp only [abs_lt, not_and_or, not_lt]
    cases hx with
    | inl h => left; exact h
    | inr h => right; exact h
  simp only [habs, ↓reduceIte]
end GaussianSobolev
