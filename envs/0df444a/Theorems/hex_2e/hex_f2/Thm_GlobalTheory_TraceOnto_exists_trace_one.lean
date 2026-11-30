-- Prove2me | Theorems.hex_2e.hex_f2.Thm_GlobalTheory_TraceOnto_exists_trace_one
-- name    : GlobalTheory.TraceOnto.exists_trace_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:41:27.37182+00:00
-- url     : https://prove2.me/theorems/2ef24bff-168b-5779-bec7-dcf5bb05d2d6
-- title:
--   Trace Onto: exists trace one
-- statement:
--   The Trace Onto construction uses the exists trace one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTraceOne.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTraceOne.lean#L32-L48

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_3c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTraceOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.TraceOnto
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.TraceOnto.exists_trace_one : ∀ (E : Type) [Field E] [NumberField E] [StarRing E],
    Formalism.HermitianLatticesTheory.IsCMUnram E → ∃ w : 𝓞 E, (w : E) + star (w : E) = 1 := by sorry
