-- Prove2me | Theorems.hex_1f.hex_95.Thm_P2M_FubiniStudyChowHeightFormula__Adr_num1_30a43e5d09a5
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_num1_30a43e5d09a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:08.66707+00:00
-- url     : https://prove2.me/theorems/1f958e85-4bb9-59ac-a734-d168312e2e44
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr num1 30a43e5d09a5: P2 M Fubini Study Chow Height Formula  Adr num1 30a43e5d09a5
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr num1 30a43e5d09a5 construction uses the P2 M Fubini Study Chow Height Formula  Adr num1 30a43e5d09a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L34-L51

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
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
open PowerSeries
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_num1_30a43e5d09a5 (m n : ℕ) {K : ℕ} (hK : K ≠ 0) :
    m.uniformBell K * n.uniformBell K * (m * K + n * K).choose (m * K) =
      (m + n).choose m * (m + n).uniformBell K := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«num1» := P2M_FubiniStudyChowHeightFormula__Adr_num1_30a43e5d09a5
