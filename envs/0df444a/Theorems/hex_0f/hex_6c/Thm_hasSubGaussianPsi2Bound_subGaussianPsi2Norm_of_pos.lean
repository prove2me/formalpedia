-- Prove2me | Theorems.hex_0f.hex_6c.Thm_hasSubGaussianPsi2Bound_subGaussianPsi2Norm_of_pos
-- name    : hasSubGaussianPsi2Bound_subGaussianPsi2Norm_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:30.172854+00:00
-- url     : https://prove2.me/theorems/0f6c3219-dc0c-5abd-9ab7-7f923eb7fe66
-- title:
--   has Sub Gaussian Psi2 Bound sub Gaussian Psi2 Norm of pos: has Sub Gaussian Psi2 Bound sub Gaussian Psi2 Norm of pos
-- statement:
--   The has Sub Gaussian Psi2 Bound sub Gaussian Psi2 Norm of pos construction uses the has Sub Gaussian Psi2 Bound sub Gaussian Psi2 Norm of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L157-L161
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L157-L161

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]

theorem hasSubGaussianPsi2Bound_subGaussianPsi2Norm_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hpos : 0 < subGaussianPsi2Norm X μ) :
    HasSubGaussianPsi2Bound X μ (subGaussianPsi2Norm X μ) := by sorry
