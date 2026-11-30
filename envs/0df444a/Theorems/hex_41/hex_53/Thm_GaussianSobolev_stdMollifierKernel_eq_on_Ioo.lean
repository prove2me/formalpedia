-- Prove2me | Theorems.hex_41.hex_53.Thm_GaussianSobolev_stdMollifierKernel_eq_on_Ioo
-- name    : GaussianSobolev.stdMollifierKernel_eq_on_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:23.628734+00:00
-- url     : https://prove2.me/theorems/4153961a-54ed-522f-a625-ec0c6dc3908d
-- title:
--   Gaussian Sobolev: std Mollifier Kernel eq on Ioo
-- statement:
--   On (-1, 1), stdMollifierKernel equals exp(-1/(1-x²))
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L313-L318
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L313-L318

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

theorem GaussianSobolev.stdMollifierKernel_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    stdMollifierKernel x = Real.exp (-1 / (1 - x^2)) := by sorry
