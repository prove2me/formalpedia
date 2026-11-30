-- Prove2me | Theorems.hex_37.hex_f4.Thm_GlobalTheory_lintegral_enorm_sub_le_of_hasDerivAt_of_le
-- name    : GlobalTheory.lintegral_enorm_sub_le_of_hasDerivAt_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:41.476418+00:00
-- url     : https://prove2.me/theorems/37f44b31-cd7a-40c5-a7aa-e94f2b946d3f
-- title:
--   Global Theory: lintegral enorm sub le of has Deriv At of le
-- statement:
--   The Global Theory construction uses the lintegral enorm sub le of has Deriv At of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L81-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L81-L124

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology

theorem GlobalTheory.lintegral_enorm_sub_le_of_hasDerivAt_of_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F F' : ℝ → α → ℂ) (h : ∀ x s, HasDerivAt (fun r => F r x) (F' s x) s)
    (hi : ∀ s, Integrable (F s) μ) {a b : ℝ} (hab : a ≤ b) (C : ENNReal)
    (hC : ∀ s ∈ Icc a b, ∫⁻ x, ‖F' s x‖ₑ ∂μ ≤ C) :
    ∫⁻ x, ‖F b x - F a x‖ₑ ∂μ ≤ C * ENNReal.ofReal (b - a) := by sorry
