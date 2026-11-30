-- Prove2me | Theorems.hex_06.hex_a0.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_eq_ub_e505c71dcbe8
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_eq_ub_e505c71dcbe8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:04.481146+00:00
-- url     : https://prove2.me/theorems/06a0ae46-f06d-5d05-93ed-054c3cf0aa18
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre eq ub e505c71dcbe8: P2 M Fubini Study Chow Height Formula  Adr Pre eq ub e505c71dcbe8
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre eq ub e505c71dcbe8 construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre eq ub e505c71dcbe8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L60-L66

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_eq_ub_e505c71dcbe8 {D : Type} [CommRing D] (hc : ∀ {n : ℕ}, n ≠ 0 → ∀ {x y : D}, (n : D) * x = n * y → x = y)
    (t : D) (z : ℕ → D) (hz : ∀ k, (k.factorial : D) * z k = t ^ k) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (m.factorial : D) * ((m.uniformBell n : D) * z (m * n)) = z n ^ m := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«eq_ub» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_eq_ub_e505c71dcbe8
