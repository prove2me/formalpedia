-- Prove2me | Theorems.hex_0e.hex_5b.Thm_subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm
-- name    : subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:20.373721+00:00
-- url     : https://prove2.me/theorems/0e5b1b12-6767-5062-96b2-74b61fc1fbe8
-- title:
--   sub Gaussian Psi2 Norm le max Sub Gaussian Psi2 Norm: sub Gaussian Psi2 Norm le max Sub Gaussian Psi2 Norm
-- statement:
--   The sub Gaussian Psi2 Norm le max Sub Gaussian Psi2 Norm construction uses the sub Gaussian Psi2 Norm le max Sub Gaussian Psi2 Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L293-L301
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L293-L301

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

theorem subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure Ω}
    (i : Fin n) :
    subGaussianPsi2Norm (X i) μ ≤ maxSubGaussianPsi2Norm X μ := by sorry
