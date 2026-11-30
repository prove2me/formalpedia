-- Prove2me | Theorems.hex_19.hex_dd.Thm_HansonWright_randomQuadraticForm_aemeasurable
-- name    : HansonWright.randomQuadraticForm_aemeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:57.267542+00:00
-- url     : https://prove2.me/theorems/19dd4ebe-50d4-55f5-a720-9d0a40bcae6d
-- title:
--   Hanson Wright: random Quadratic Form aemeasurable
-- statement:
--   The Hanson Wright construction uses the random Quadratic Form aemeasurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L710-L718
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L710-L718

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

theorem HansonWright.randomQuadraticForm_aemeasurable {μ : Measure Ω} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (randomQuadraticForm A X) μ := by sorry
