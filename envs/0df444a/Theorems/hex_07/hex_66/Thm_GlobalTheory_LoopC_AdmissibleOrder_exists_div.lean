-- Prove2me | Theorems.hex_07.hex_66.Thm_GlobalTheory_LoopC_AdmissibleOrder_exists_div
-- name    : GlobalTheory.LoopC.AdmissibleOrder.exists_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:34:58.956046+00:00
-- url     : https://prove2.me/theorems/0766bacb-ec78-5f81-b729-0ddd6c6eaa0a
-- title:
--   Admissible Order: exists div
-- statement:
--   The Admissible Order construction uses the exists div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPowLeCardFlagQuotient.lean#L79-L92

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_5e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.AdmissibleOrder
open GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}

theorem GlobalTheory.LoopC.AdmissibleOrder.exists_div {g : ℕ} {x : S.V} (hx : x ∈ Λ) (h : ModG S Λ g x) : ∃ w ∈ Λ, (g : 𝓞 E) • w = x := by sorry
