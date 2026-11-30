-- Prove2me | Theorems.hex_37.hex_c2.Thm_HansonWright_frobeniusNormSq_conjTranspose
-- name    : HansonWright.frobeniusNormSq_conjTranspose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:59.416165+00:00
-- url     : https://prove2.me/theorems/37c229d1-fad8-52d5-8574-51a2451d7940
-- title:
--   Hanson Wright: frobenius Norm Sq conj Transpose
-- statement:
--   The Hanson Wright construction uses the frobenius Norm Sq conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1583-L1587
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1583-L1587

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

theorem HansonWright.frobeniusNormSq_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq A.conjTranspose = frobeniusNormSq A := by sorry
