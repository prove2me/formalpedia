-- Prove2me | Theorems.hex_23.hex_c5.Thm_GlobalTheory_LogCris_CupModel_isNilpotent_of_mem
-- name    : GlobalTheory.LogCris.CupModel.isNilpotent_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:04:07.702419+00:00
-- url     : https://prove2.me/theorems/23c5fd19-e29e-5d4f-8525-7f09d02baf81
-- title:
--   Cup Model: is Nilpotent of mem
-- statement:
--   The Cup Model construction uses the is Nilpotent of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L54-L65

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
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
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}

theorem GlobalTheory.LogCris.CupModel.isNilpotent_of_mem (T : Thick L) {x : T.B} (hx : x ∈ T.J) : IsNilpotent x := by sorry
