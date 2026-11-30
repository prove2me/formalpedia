-- Prove2me | Theorems.hex_0e.hex_30.Thm_RMT_sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
-- name    : RMT.sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:16.893195+00:00
-- url     : https://prove2.me/theorems/0e30e5c6-706e-5722-b197-6bb2fb0aed82
-- title:
--   RMT: sample Covariance Deviation Operator Norm le two mul of quarter centered quadratic net
-- statement:
--   The RMT construction uses the sample Covariance Deviation Operator Norm le two mul of quarter centered quadratic net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L967-L979
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L967-L979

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

theorem RMT.sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
    {m n : ℕ} {u : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet,
      |(m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ u) :
    sampleCovarianceDeviationOperatorNorm A ≤ 2 * u := by sorry
