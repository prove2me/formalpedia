-- Prove2me | Theorems.hex_2d.hex_d4.Thm_WSSRobust_lemma_19
-- name    : WSSRobust.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:09:06.718016+00:00
-- url     : https://prove2.me/theorems/2dd4965a-4993-5a6b-b189-dcde121454f7
-- title:
--   Lemma 19 (quantum two-point bound): $\max_i\mathbb E^{\omega_i}[d(\hat\vartheta,\vartheta_i)]\ge\tfrac s2(1-T(\omega_1,\omega_2))$
-- statement:
--   Let $\vartheta_1,\vartheta_2$ be two points of a metric space at distance $s$, and $\omega_1,\omega_2$ two states on the same finite-dimensional space. For every measurement (a POVM on any measurable outcome space) and every measurable estimator $\hat\vartheta$, $\max_{i\in\{1,2\}}\mathbb E^{\omega_i}_{\rm meas}[d(\hat\vartheta,\vartheta_i)]\ge\tfrac s2(1-T(\omega_1,\omega_2))$ (eq. (28)). Expectations are taken in $[0,\infty]$.
--
--   Differences from the source:
--   - encoding: every measurement on n copies and every estimator → every Protocol: an OperatorPOVM on a measurable outcome space in Type and a measurable estimator into ℝ^d; expectations as [0,∞]-valued lower integrals; reason: no finiteness of the outcome space is assumed; lower integrals need no integrability hypothesis and agree with the paper's expectations
--   - encoding: candidate values of an estimand in a metric d → points of a MetricSpace Θ carrying a σ-algebra in which open sets are measurable; reason: needed for the estimator to be measurable; Borel σ-algebras qualify
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 19, p. 13

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

/-- Lemma 19 (Two-point bound), arXiv:2610.03582v3, p. 13, eq. (28). Let `ϑ₁, ϑ₂` be two
candidate values of an estimand in a metric space, at distance `s = dist ϑ₁ ϑ₂`, and `ω₁, ω₂`
two states on the same finite-dimensional space. Then for every measurement (a POVM on any
measurable outcome space) and every measurable estimator `ϑ̂`,
`max_{i ∈ {1,2}} E^{ω_i}_meas[d(ϑ̂, ϑ_i)] ≥ (s/2)(1 − T(ω₁, ω₂))` (expectations in `[0, ∞]`). -/
theorem lemma_19 {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {I : Type*} [Fintype I] [DecidableEq I] {O : Type*} [MeasurableSpace O]
    (M : OperatorPOVM I O) (θhat : O → Θ) (hθ : Measurable θhat) (ϑ₁ ϑ₂ : Θ)
    (ω₁ ω₂ : Matrix I I ℂ) (h₁ : IsDensityMatrix ω₁) (h₂ : IsDensityMatrix ω₂) :
    ENNReal.ofReal (dist ϑ₁ ϑ₂ / 2 * (1 - traceDist ω₁ ω₂)) ≤
      max (∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₁) ∂(bornLaw M ω₁ h₁))
        (∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₂) ∂(bornLaw M ω₂ h₂)) := by sorry

end WSSRobust
