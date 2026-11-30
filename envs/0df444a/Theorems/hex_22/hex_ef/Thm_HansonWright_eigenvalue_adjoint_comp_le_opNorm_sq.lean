-- Prove2me | Theorems.hex_22.hex_ef.Thm_HansonWright_eigenvalue_adjoint_comp_le_opNorm_sq
-- name    : HansonWright.eigenvalue_adjoint_comp_le_opNorm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:53.986384+00:00
-- url     : https://prove2.me/theorems/22efa34e-da2a-57d7-ab3c-be0ab36b4a56
-- title:
--   Hanson Wright: eigenvalue adjoint comp le op Norm sq
-- statement:
--   The Hanson Wright construction uses the eigenvalue adjoint comp le op Norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1626-L1654
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1626-L1654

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

theorem HansonWright.eigenvalue_adjoint_comp_le_opNorm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →L[ℝ] E) (i : Fin (Module.finrank ℝ E)) :
    let S : E →L[ℝ] E := ContinuousLinearMap.adjoint T ∘L T
    let hSpos : S.toLinearMap.IsPositive :=
      (ContinuousLinearMap.isPositive_adjoint_comp_self T).toLinearMap
    hSpos.isSymmetric.eigenvalues rfl i ≤ ‖T‖ ^ 2 := by sorry
