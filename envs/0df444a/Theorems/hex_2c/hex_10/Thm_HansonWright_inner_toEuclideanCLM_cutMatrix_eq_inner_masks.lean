-- Prove2me | Theorems.hex_2c.hex_10.Thm_HansonWright_inner_toEuclideanCLM_cutMatrix_eq_inner_masks
-- name    : HansonWright.inner_toEuclideanCLM_cutMatrix_eq_inner_masks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:36.656725+00:00
-- url     : https://prove2.me/theorems/2c10bc7f-f26d-5064-bcf1-15bfcde95702
-- title:
--   Hanson Wright: inner to Euclidean CLM cut Matrix eq inner masks
-- statement:
--   The Hanson Wright construction uses the inner to Euclidean CLM cut Matrix eq inner masks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L340-L355
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L340-L355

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

theorem HansonWright.inner_toEuclideanCLM_cutMatrix_eq_inner_masks {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (cutMatrix A s) x) y =
      inner ℝ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (coordinateMask ((Finset.univ : Finset (Fin n)) \ s) x))
        (coordinateMask s y) := by sorry
