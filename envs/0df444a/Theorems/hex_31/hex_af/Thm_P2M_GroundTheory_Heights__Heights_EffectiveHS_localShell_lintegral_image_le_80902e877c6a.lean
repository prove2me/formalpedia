-- Prove2me | Theorems.hex_31.hex_af.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_image_le_80902e877c6a
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_image_le_80902e877c6a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:25.816132+00:00
-- url     : https://prove2.me/theorems/31aff73e-53f8-53bb-965b-f4573a19984b
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral image le 80902e877c6a: P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral image le 80902e877c6a
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral image le 80902e877c6a construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral image le 80902e877c6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L39-L47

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_image_le_80902e877c6a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {N : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hN : MeasurableSet N)
    (hf' : ∀ z ∈ N, HasFDerivWithinAt f (f' z) N z) (hf : InjOn f N) {j : ℝ}
    (hJ : ∀ z ∈ N, |(f' z).det| ≤ j) (g : E → ENNReal) :
    ∫⁻ u in f '' N, g u ∂μ ≤ ENNReal.ofReal j * ∫⁻ z in N, g (f z) ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_lintegral_image_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_image_le_80902e877c6a
