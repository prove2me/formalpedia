-- Prove2me | Theorems.hex_0a.hex_d5.Thm_HansonWright_subtypeMask_subtype_randomVector
-- name    : HansonWright.subtypeMask_subtype_randomVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:38:48.297351+00:00
-- url     : https://prove2.me/theorems/0ad53fb3-57cc-575d-99ca-c0438bdde90d
-- title:
--   Hanson Wright: subtype Mask subtype random Vector
-- statement:
--   The Hanson Wright construction uses the subtype Mask subtype random Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L249-L256
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L249-L256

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
omit [MeasurableSpace Ω]

theorem HansonWright.subtypeMask_subtype_randomVector {n : ℕ} (s : Finset (Fin n))
    (X : Fin n → Ω → ℝ) :
    (fun ω => subtypeMask s (fun i : s => X i ω)) =
      fun ω => coordinateMask s (randomVector X ω) := by sorry
