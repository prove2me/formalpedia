-- Prove2me | Theorems.hex_1a.hex_d3.Thm_HansonWright_exp_neg_le_one_sub_add_sq
-- name    : HansonWright.exp_neg_le_one_sub_add_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:28.985719+00:00
-- url     : https://prove2.me/theorems/1ad33fac-96d7-5d40-aca1-efe418e46cd0
-- title:
--   Hanson Wright: exp neg le one sub add sq
-- statement:
--   A global quadratic upper bound for the negative exponential on the nonnegative half-line.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1690-L1705
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1690-L1705

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.exp_neg_le_one_sub_add_sq {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 := by sorry
