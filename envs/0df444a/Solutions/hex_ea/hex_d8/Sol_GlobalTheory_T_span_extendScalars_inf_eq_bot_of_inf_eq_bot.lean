-- Prove2me | solution 1 for GlobalTheory.T.span_extendScalars_inf_eq_bot_of_inf_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:57:25.36842+00:00
-- url     : https://prove2.me/submissions/d800911b-226c-470a-9d93-a50991384cee

import Mathlib
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanExtendScalarsInfEqBotOfInfEqBot
import Mathlib
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanExtendScalarsInfEqBotOfInfEqBotStatement
import Theorems.hex_d0.hex_cd.Thm_GlobalTheory_span_map_inf_eq_bot_of_inf_eq_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] {L : Type} [Field L] (f : k →+* L) {a : ℕ} (W₁ W₂ : Submodule k (Fin a → k)), W₁ ⊓ W₂ = ⊥ → Submodule.span L ((fun v => f ∘ v) '' (W₁ : Set (Fin a → k))) ⊓ Submodule.span L ((fun v => f ∘ v) '' (W₂ : Set (Fin a → k))) = ⊥ := by
  first | exact @GlobalTheory.span_map_inf_eq_bot_of_inf_eq_bot | exact GlobalTheory.span_map_inf_eq_bot_of_inf_eq_bot | (intros; apply GlobalTheory.span_map_inf_eq_bot_of_inf_eq_bot <;> assumption)
end _root_.GlobalTheory.T
