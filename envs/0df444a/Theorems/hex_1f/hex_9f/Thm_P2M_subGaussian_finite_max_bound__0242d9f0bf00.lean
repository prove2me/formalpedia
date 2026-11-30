-- Prove2me | Theorems.hex_1f.hex_9f.Thm_P2M_subGaussian_finite_max_bound__0242d9f0bf00
-- name    : P2M_subGaussian_finite_max_bound__0242d9f0bf00
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:50.268869+00:00
-- url     : https://prove2.me/theorems/1f9f131c-7a7c-5617-bbb2-9167fc046312
-- title:
--   P2 M sub Gaussian finite max bound  0242d9f0bf00: P2 M sub Gaussian finite max bound  0242d9f0bf00
-- statement:
--   Variant of `subGaussian_finite_max_bound` with diameter bound D and no fixed basepoint.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L856-L935
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L856-L935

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

theorem P2M_subGaussian_finite_max_bound__0242d9f0bf00 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (T : Finset A) (hT : 2 ≤ T.card)
    (D : ℝ) (hD : 0 < D) (hdiam : Metric.diam (T : Set A) ≤ D)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int : ∀ t s : A, Integrable (fun ω => X t ω - X s ω) μ)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ, Integrable (fun ω => exp (l * (X t ω - X s ω))) μ) :
    ∃ C : ℝ, C > 0 ∧ C ≤ sqrt 2 ∧ ∀ t₀ ∈ T,
      μ[fun ω => ⨆ t ∈ T, (X t ω - X t₀ ω)] ≤ C * σ * D * sqrt (log T.card) := by sorry

alias «subGaussian_finite_max_bound'» := P2M_subGaussian_finite_max_bound__0242d9f0bf00
