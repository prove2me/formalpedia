-- Prove2me | Theorems.hex_2c.hex_b3.Thm_GaussianSobolev_memW12Gaussian_iff_sobolevNormSq_lt_top
-- name    : GaussianSobolev.memW12Gaussian_iff_sobolevNormSq_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:46.732047+00:00
-- url     : https://prove2.me/theorems/2cb3e95a-b467-506d-a4d1-17342b1a9137
-- title:
--   Gaussian Sobolev: mem W12 Gaussian iff sobolev Norm Sq lt top
-- statement:
--   The Gaussian Sobolev construction uses the mem W12 Gaussian iff sobolev Norm Sq lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L79-L98
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L79-L98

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

theorem GaussianSobolev.memW12Gaussian_iff_sobolevNormSq_lt_top {f : E n → ℝ}
    {γ : Measure (E n)} :
    MemW12Gaussian n f γ ↔
      GaussianSobolevNormSq n f γ < ⊤ ∧
      AEStronglyMeasurable f γ ∧
      AEStronglyMeasurable (fun x ↦ fderiv ℝ f x) γ := by sorry
