-- Prove2me | Theorems.hex_47.hex_d5.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_fil_mul_le_43d0c4a2fe20
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Sup_fil_mul_le_43d0c4a2fe20
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:10.568282+00:00
-- url     : https://prove2.me/theorems/47d595b7-10da-59cd-87d6-824224d5f8c7
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Sup fil mul le 43d0c4a2fe20: P2 M Fubini Study Chow Height Formula  Adr Sup fil mul le 43d0c4a2fe20
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Sup fil mul le 43d0c4a2fe20 construction uses the P2 M Fubini Study Chow Height Formula  Adr Sup fil mul le 43d0c4a2fe20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L20-L26

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}

theorem P2M_FubiniStudyChowHeightFormula__Adr_Sup_fil_mul_le_43d0c4a2fe20 (δ : DividedPowers J) (m n : ℕ) : fil δ m * fil δ n ≤ fil δ (m + n) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Sup».«fil_mul_le» := P2M_FubiniStudyChowHeightFormula__Adr_Sup_fil_mul_le_43d0c4a2fe20
