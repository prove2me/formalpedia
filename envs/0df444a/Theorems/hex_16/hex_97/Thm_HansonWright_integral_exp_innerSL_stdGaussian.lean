-- Prove2me | Theorems.hex_16.hex_97.Thm_HansonWright_integral_exp_innerSL_stdGaussian
-- name    : HansonWright.integral_exp_innerSL_stdGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:09.771878+00:00
-- url     : https://prove2.me/theorems/1697d58b-0799-584c-8a4e-7a069c8bbc7c
-- title:
--   Hanson Wright: integral exp inner SL std Gaussian
-- statement:
--   The Hanson Wright construction uses the integral exp inner SL std Gaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L84-L89
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L84-L89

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

theorem HansonWright.integral_exp_innerSL_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (t : ℝ) :
    ∫ x : E, exp (t * inner ℝ v x) ∂(stdGaussian E) =
      exp (‖v‖ ^ 2 * t ^ 2 / 2) := by sorry
