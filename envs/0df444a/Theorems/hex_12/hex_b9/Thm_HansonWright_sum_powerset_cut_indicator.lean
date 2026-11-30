-- Prove2me | Theorems.hex_12.hex_b9.Thm_HansonWright_sum_powerset_cut_indicator
-- name    : HansonWright.sum_powerset_cut_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:22.518934+00:00
-- url     : https://prove2.me/theorems/12b993b4-6b21-5d9a-bf5f-da132dba15e2
-- title:
--   Hanson Wright: sum powerset cut indicator
-- statement:
--   The Hanson Wright construction uses the sum powerset cut indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L491-L498
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L491-L498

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

theorem HansonWright.sum_powerset_cut_indicator {n : ℕ} (i j : Fin n) (a : ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (if i ∈ s ∧ j ∉ s then a else 0)) =
      (((Finset.univ : Finset (Fin n)).powerset.filter
        (fun s => i ∈ s ∧ j ∉ s)).card : ℝ) * a := by sorry
