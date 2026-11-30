-- Prove2me | Theorems.hex_3d.hex_36.Thm_GlobalTheory_KZ_ES_CongruenceDescent_pow_mem_Gamma_mul
-- name    : GlobalTheory.KZ.ES.CongruenceDescent.pow_mem_Gamma_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:42.754171+00:00
-- url     : https://prove2.me/theorems/3d36f7f6-f95f-4a21-8d54-bf743e0080f6
-- title:
--   Congruence Descent: pow mem Gamma mul
-- statement:
--   The Congruence Descent construction uses the pow mem Gamma mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelMulPowOfInvariantModPow.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelMulPowOfInvariantModPow.lean#L34-L54

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.CongruenceDescent

theorem GlobalTheory.KZ.ES.CongruenceDescent.pow_mem_Gamma_mul {L q : ℕ} (hq : q ∣ L) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma L) :
    γ ^ q ∈ CongruenceSubgroup.Gamma (L * q) := by sorry
