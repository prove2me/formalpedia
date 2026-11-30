-- Prove2me | Theorems.hex_0a.hex_3d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_nil_of_lev_5b55885a0d96
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_nil_of_lev_5b55885a0d96
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:04:00.326708+00:00
-- url     : https://prove2.me/theorems/0a3d114a-31e3-5d1d-9e73-4835e2030e30
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil nil of lev 5b55885a0d96: P2 M Fubini Study Chow Height Formula  Adr Fil nil of lev 5b55885a0d96
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil nil of lev 5b55885a0d96 construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil nil of lev 5b55885a0d96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L44-L47

import Mathlib
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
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
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr FubiniStudyChowHeightFormula₂.Adr.Fil
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_nil_of_lev_5b55885a0d96 {J : Ideal B} {δ : DividedPowers J} {n : ℕ} (h : IsLev δ n) : IsNilDP δ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«nil_of_lev» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_nil_of_lev_5b55885a0d96
