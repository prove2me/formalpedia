-- Prove2me | Theorems.hex_1d.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_bounds_on_ball_2028f2c66878
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_bounds_on_ball_2028f2c66878
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:16.451752+00:00
-- url     : https://prove2.me/theorems/1dc6e931-2862-5adc-9b0f-108f1e9cbbba
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell bounds on ball 2028f2c66878: P2 M Ground Theory Heights  Heights Effective HS local Shell bounds on ball 2028f2c66878
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell bounds on ball 2028f2c66878 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell bounds on ball 2028f2c66878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L139-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L139-L277

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_bounds_on_ball_2028f2c66878 (hP : ShellPolar.Statement) {D : ℕ} (hD : 1 ≤ D)
    {V : Set (Fin D → ℂ)} {z₀ : Fin D → ℂ} {w : (Fin D → ℂ) → Fin D → ℂ}
    {F σ : (Fin D → ℂ) → ℝ} {r ρ η τ ε F₀ σ₀ J₀ : ℝ} (hV : MeasurableSet V)
    (hNV : Metric.ball z₀ r ⊆ V) (hinj : InjOn w (Metric.ball z₀ r))
    (hder : ∀ z ∈ Metric.ball z₀ r, HasFDerivAt w (fderiv ℂ w z) z)
    (hρ : 0 < ρ) (hρN : Metric.ball 0 ρ ⊆ w '' Metric.ball z₀ r)
    (hF0 : ∀ z ∈ V, 0 ≤ F z)
    (hFb : ∀ z ∈ Metric.ball z₀ r, F₀ - τ ≤ F z ∧ F z ≤ F₀ + τ)
    (hσb : ∀ z ∈ Metric.ball z₀ r, σ₀ - τ ≤ σ z ∧ σ z ≤ σ₀ + τ)
    (hJb : ∀ z ∈ Metric.ball z₀ r,
      J₀ - τ ≤ ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 ∧
      ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 ≤ J₀ + τ)
    (hη : ∀ z ∈ V, r ≤ dist z z₀ → η ≤ localShellSq (w z) * σ z)
    (hτ : 0 < τ) (hτσ : 3 * τ < σ₀) (hτJ : τ < J₀)
    (hε : 0 < ε) (hεη : ε ^ 2 < η) (hερ : ε ^ 2 < ρ ^ 2 * (σ₀ + τ)) :
    ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
        (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ)))) ≤
      ∫⁻ z in V, ENNReal.ofReal (F z * ((localShellSq (w z) * σ z) ^ D)⁻¹ *
        extShell ε (localShellSq (w z) * σ z)) ∧
    ∫⁻ z in V, ENNReal.ofReal (F z * ((localShellSq (w z) * σ z) ^ D)⁻¹ *
        extShell ε (localShellSq (w z) * σ z)) ≤
      ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹ * (J₀ - τ)⁻¹ *
        (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ + τ) / (σ₀ - τ)))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_bounds_on_ball» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_bounds_on_ball_2028f2c66878
