-- Prove2me | Theorems.hex_35.hex_b6.Thm_subGaussian_process_centered
-- name    : subGaussian_process_centered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:55.024556+00:00
-- url     : https://prove2.me/theorems/35b64af2-cb75-591f-9b07-0db9df2cbec1
-- title:
--   sub Gaussian process centered: sub Gaussian process centered
-- statement:
--   If a sub-Gaussian process satisfies the MGF bound and has exponential integrability,
--   then the increment `X s - X t` has zero mean.
--
--   **Proof idea:** The MGF `M(l) = E[exp(l * (X s - X t))]` satisfies:
--   1. `M(l) ≤ exp(l² σ² d(s,t)² / 2)` for all `l` (sub-Gaussian bound)
--   2. At `l = 0`: `M(0) = 1` and RHS = 1
--   3. `M'(0) = E[X s - X t]` (by `deriv_mgf_zero`)
--   4. Since `M(l) ≤ f(l)` where `f(l) = exp(l² σ² d² / 2)`, and `f'(0) = 0`,
--      we get `E[X s - X t] ≤ 0` by comparing derivatives at a touching point.
--   5. By symmetry (swapping s and t), `E[X t - X s] ≤ 0`, i.e., `E[X s - X t] ≥ 0`.
--   6. Therefore `E[X s - X t] = 0`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L973-L1035
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L973-L1035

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

theorem subGaussian_process_centered {Ω : Type*} [MeasurableSpace Ω]
    {A : Type*} [PseudoMetricSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ}
    (hX : IsSubGaussianProcess μ X σ) (s t : A)
    (hX_int_exp : ∀ l : ℝ, Integrable (fun ω => exp (l * (X s ω - X t ω))) μ) :
    ∫ ω, (X s ω - X t ω) ∂μ = 0 := by sorry
