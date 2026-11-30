-- Prove2me | Theorems.hex_26.hex_9b.Thm_GaussianSobolev_smoothCutoff_eq_smoothTransition
-- name    : GaussianSobolev.smoothCutoff_eq_smoothTransition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:12.373368+00:00
-- url     : https://prove2.me/theorems/269b693c-30e4-5c67-8623-0ed78f180ee8
-- title:
--   Gaussian Sobolev: smooth Cutoff eq smooth Transition
-- statement:
--   The Gaussian Sobolev construction uses the smooth Cutoff eq smooth Transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L106-L109
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L106-L109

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

theorem GaussianSobolev.smoothCutoff_eq_smoothTransition (x : ℝ) :
    smoothCutoff x = Real.smoothTransition (2 - |x|) := by sorry
