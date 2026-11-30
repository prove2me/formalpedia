-- Prove2me | Theorems.hex_44.hex_3e.Thm_GlobalTheory_Sieg_EisQ_eisensteinFxConstantTerm_rationalIndex_eq
-- name    : GlobalTheory.Sieg.EisQ.eisensteinFxConstantTerm_rationalIndex_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:28.403663+00:00
-- url     : https://prove2.me/theorems/443ef4e1-1f59-52d5-b266-97a3587dadcf
-- title:
--   Eis Q: eisenstein Fx Constant Term rational Index eq
-- statement:
--   The Eis Q construction uses the eisenstein Fx Constant Term rational Index eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasQExpansionSmoothedEisensteinFxWeightOne.lean#L144-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasQExpansionSmoothedEisensteinFxWeightOne.lean#L144-L157

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSmoothedEisensteinFxWeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.EisQ

theorem GlobalTheory.Sieg.EisQ.eisensteinFxConstantTerm_rationalIndex_eq (j : ℕ) {M : ℕ} (hM : 0 < M) (a b : ℤ) :
    f0 j ![(a : ℚ) / M, (b : ℚ) / M] = const0 j M (ee (1 / (M : ℂ))) a b := by sorry
