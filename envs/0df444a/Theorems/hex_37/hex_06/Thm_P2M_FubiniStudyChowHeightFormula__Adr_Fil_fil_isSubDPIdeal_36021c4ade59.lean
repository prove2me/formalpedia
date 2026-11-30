-- Prove2me | Theorems.hex_37.hex_06.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:02.866659+00:00
-- url     : https://prove2.me/theorems/3706fabc-e999-57e2-97ef-fff7b6d6299c
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil fil is Sub DPIdeal 36021c4ade59: P2 M Fubini Study Chow Height Formula  Adr Fil fil is Sub DPIdeal 36021c4ade59
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil fil is Sub DPIdeal 36021c4ade59 construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil fil is Sub DPIdeal 36021c4ade59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L38-L42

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59 {J : Ideal B} (δ : DividedPowers J) (N : ℕ) (hN : 1 ≤ N) :
    δ.IsSubDPIdeal (fil δ N) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«fil_isSubDPIdeal» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59
