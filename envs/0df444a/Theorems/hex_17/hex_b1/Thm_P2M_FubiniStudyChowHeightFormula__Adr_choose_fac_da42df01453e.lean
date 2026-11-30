-- Prove2me | Theorems.hex_17.hex_b1.Thm_P2M_FubiniStudyChowHeightFormula__Adr_choose_fac_da42df01453e
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_choose_fac_da42df01453e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:04:11.73426+00:00
-- url     : https://prove2.me/theorems/17b169d3-51ec-5808-b373-0f82724dba5d
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr choose fac da42df01453e: P2 M Fubini Study Chow Height Formula  Adr choose fac da42df01453e
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr choose fac da42df01453e construction uses the P2 M Fubini Study Chow Height Formula  Adr choose fac da42df01453e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L30-L32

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_choose_fac_da42df01453e (a b : ℕ) : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«choose_fac» := P2M_FubiniStudyChowHeightFormula__Adr_choose_fac_da42df01453e
