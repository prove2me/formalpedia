-- Prove2me | Theorems.hex_38.hex_11.Thm_integrable_of_integrable_exp_all
-- name    : integrable_of_integrable_exp_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:53.247578+00:00
-- url     : https://prove2.me/theorems/381190a4-c61a-534c-a354-a9168ae378ca
-- title:
--   integrable of integrable exp all: integrable of integrable exp all
-- statement:
--   If `exp(l * Y)` is integrable for all `l : ℝ`, then `Y` is integrable.
--
--   This follows from the fact that when `integrableExpSet Y μ = univ`, we have
--   `0 ∈ interior(integrableExpSet Y μ)`, and Mathlib provides that `Y^p` is
--   integrable for any `p ≥ 0` in this case.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L949-L960
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L949-L960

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

theorem integrable_of_integrable_exp_all {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω}
    (h : ∀ l : ℝ, Integrable (fun ω => exp (l * Y ω)) μ) :
    Integrable Y μ := by sorry
