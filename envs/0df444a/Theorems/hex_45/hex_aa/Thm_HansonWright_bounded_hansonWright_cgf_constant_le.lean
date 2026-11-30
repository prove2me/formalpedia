-- Prove2me | Theorems.hex_45.hex_aa.Thm_HansonWright_bounded_hansonWright_cgf_constant_le
-- name    : HansonWright.bounded_hansonWright_cgf_constant_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:51.136021+00:00
-- url     : https://prove2.me/theorems/45aa80dd-a1ae-5cb4-957e-b3b9ab8067e8
-- title:
--   Hanson Wright: bounded hanson Wright cgf constant le
-- statement:
--   The Hanson Wright construction uses the bounded hanson Wright cgf constant le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L730-L740
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L730-L740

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

theorem HansonWright.bounded_hansonWright_cgf_constant_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {K C : ℝ}
    (hC_bound : 2 * entrywiseL1Norm A ^ 2 ≤ C * frobeniusNorm A ^ 2) (l : ℝ) :
    2 * (K ^ 2 * entrywiseL1Norm A) ^ 2 * l ^ 2 ≤
      C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by sorry
