-- Prove2me | Theorems.hex_33.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_lower_147eb87b13c0
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_lower_147eb87b13c0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:25.693563+00:00
-- url     : https://prove2.me/theorems/33d3620a-7cc5-5b2c-8229-3e6875c8cbeb
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise lower 147eb87b13c0: P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise lower 147eb87b13c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise lower 147eb87b13c0 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise lower 147eb87b13c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L98-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L98-L124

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_lower_147eb87b13c0 (D : ℕ) {F σ q ε F₀ σ₀ τ : ℝ} (hF : 0 ≤ F) (hF' : F₀ - τ ≤ F)
    (hσl : 0 < σ₀ - τ) (hσ1 : σ₀ - τ ≤ σ) (hσ2 : σ ≤ σ₀ + τ) (hε : 0 < ε) :
    ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹) *
        (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator
          (fun x => ENNReal.ofReal ((x ^ D)⁻¹)) q ≤
      ENNReal.ofReal (F * ((q * σ) ^ D)⁻¹ * extShell ε (q * σ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_pointwise_lower» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_lower_147eb87b13c0
