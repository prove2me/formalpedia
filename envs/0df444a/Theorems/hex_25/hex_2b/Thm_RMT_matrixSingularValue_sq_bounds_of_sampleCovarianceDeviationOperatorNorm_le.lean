-- Prove2me | Theorems.hex_25.hex_2b.Thm_RMT_matrixSingularValue_sq_bounds_of_sampleCovarianceDeviationOperatorNorm_le
-- name    : RMT.matrixSingularValue_sq_bounds_of_sampleCovarianceDeviationOperatorNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:17.909266+00:00
-- url     : https://prove2.me/theorems/252ba186-02b0-573e-8d87-b6804930fb40
-- title:
--   RMT: matrix Singular Value sq bounds of sample Covariance Deviation Operator Norm le
-- statement:
--   The RMT construction uses the matrix Singular Value sq bounds of sample Covariance Deviation Operator Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L293-L319
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L293-L319

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.matrixSingularValue_sq_bounds_of_sampleCovarianceDeviationOperatorNorm_le
    {m n k : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {δ : ℝ} (hδ : sampleCovarianceDeviationOperatorNorm A ≤ δ) (hk : k < n) :
    (m : ℝ) * (1 - δ) ≤ matrixSingularValue A k ^ 2 ∧
      matrixSingularValue A k ^ 2 ≤ (m : ℝ) * (1 + δ) := by sorry
