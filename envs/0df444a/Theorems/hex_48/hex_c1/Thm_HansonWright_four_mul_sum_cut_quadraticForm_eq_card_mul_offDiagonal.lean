-- Prove2me | Theorems.hex_48.hex_c1.Thm_HansonWright_four_mul_sum_cut_quadraticForm_eq_card_mul_offDiagonal
-- name    : HansonWright.four_mul_sum_cut_quadraticForm_eq_card_mul_offDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:27.610181+00:00
-- url     : https://prove2.me/theorems/48c15c55-e388-52f4-a986-afdc4ff5656c
-- title:
--   Hanson Wright: four mul sum cut quadratic Form eq card mul off Diagonal
-- statement:
--   The Hanson Wright construction uses the four mul sum cut quadratic Form eq card mul off Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L500-L567
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L500-L567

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

theorem HansonWright.four_mul_sum_cut_quadraticForm_eq_card_mul_offDiagonal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    4 * (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      quadraticForm (cutMatrix A s) x) =
      (((Finset.univ : Finset (Fin n)).powerset).card : ℝ) *
        quadraticForm (offDiagonalMatrix A) x := by sorry
