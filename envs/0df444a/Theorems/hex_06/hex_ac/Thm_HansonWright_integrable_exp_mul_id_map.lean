-- Prove2me | Theorems.hex_06.hex_ac.Thm_HansonWright_integrable_exp_mul_id_map
-- name    : HansonWright.integrable_exp_mul_id_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:05.062128+00:00
-- url     : https://prove2.me/theorems/06ac88ac-0af3-54f1-b8e1-a346bf8428fe
-- title:
--   Hanson Wright: integrable exp mul id map
-- statement:
--   The Hanson Wright construction uses the integrable exp mul id map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2246-L2252
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2246-L2252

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

theorem HansonWright.integrable_exp_mul_id_map {μ : Measure Ω} {X : Ω → ℝ}
    {t : ℝ} (hX : AEMeasurable X μ) (h : Integrable (fun ω => exp (t * X ω)) μ) :
    Integrable (fun x : ℝ => exp (t * id x)) (μ.map X) := by sorry
