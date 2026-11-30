-- Prove2me | Theorems.hex_32.hex_5d.Thm_GaussianSobolev_smoothCutoffR_eq_zero_of_norm_ge
-- name    : GaussianSobolev.smoothCutoffR_eq_zero_of_norm_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:49.52734+00:00
-- url     : https://prove2.me/theorems/325d80f9-9c65-590a-85ce-8431a09a7b28
-- title:
--   Gaussian Sobolev: smooth Cutoff R eq zero of norm ge
-- statement:
--   The Gaussian Sobolev construction uses the smooth Cutoff R eq zero of norm ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L194-L200
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L194-L200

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

theorem GaussianSobolev.smoothCutoffR_eq_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {x : E n}
    (hx : 2 * R ≤ ‖x‖) : smoothCutoffR R x = 0 := by sorry
