-- Prove2me | Theorems.hex_17.hex_63.Thm_GlobalTheory_NilpotentFlat_rTensor_injective_of_quotient_module
-- name    : GlobalTheory.NilpotentFlat.rTensor_injective_of_quotient_module
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:14.865172+00:00
-- url     : https://prove2.me/theorems/17637ce8-6c7c-4849-a5ca-c38a4d2814d1
-- title:
--   Nilpotent Flat: r Tensor injective of quotient module
-- statement:
--   The Nilpotent Flat construction uses the r Tensor injective of quotient module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L93-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L93-L106

import Mathlib
import Definitions.hex_29.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorInjectiveOfPowSmulEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap Function
open GlobalTheory GlobalTheory.NilpotentFlat
variable {B : Type} [CommRing B]

theorem GlobalTheory.NilpotentFlat.rTensor_injective_of_quotient_module (I : Ideal B) {K L M : Type} [AddCommGroup K]
    [Module B K] [AddCommGroup L] [Module B L] [AddCommGroup M] [Module B M] (i : K →ₗ[B] L)
    (π : L →ₗ[B] M) (hex : Exact i π) (hπ : Surjective π)
    [Module.Flat (B ⧸ I) ((B ⧸ I) ⊗[B] M)] (hI : Injective (i.rTensor (B ⧸ I)))
    (N : Type) [AddCommGroup N] [Module (B ⧸ I) N] [Module B N] [IsScalarTower B (B ⧸ I) N] :
    Injective (i.rTensor N) := by sorry
