-- Prove2me | Theorems.hex_12.hex_d6.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_mul_2faf899f5161
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_mul_2faf899f5161
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:20:05.101524+00:00
-- url     : https://prove2.me/theorems/12d662b1-9c56-5059-affa-f08fc91796ce
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre fact mul 2faf899f5161: P2 M Fubini Study Chow Height Formula  Adr Pre fact mul 2faf899f5161
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre fact mul 2faf899f5161 construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre fact mul 2faf899f5161 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L41-L48

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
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
open FubiniStudyChowHeightFormula₂.Adr.Pre
open GlobalTheory.PDA.Model TensorProduct
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_mul_2faf899f5161 {D : Type} [CommRing D] (u : ℕ → D) (h0 : u 0 = 1)
    (hm : ∀ m n, u m * u n = ((m + n).choose m : D) * u (m + n)) (n : ℕ) :
    (n.factorial : D) * u n = u 1 ^ n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«fact_mul» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_mul_2faf899f5161
