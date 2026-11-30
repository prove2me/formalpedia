-- Prove2me | Theorems.hex_10.hex_69.Thm_GlobalTheory_NilpotentFlat_rTensor_injective_of_flat_baseChange
-- name    : GlobalTheory.NilpotentFlat.rTensor_injective_of_flat_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:51.927257+00:00
-- url     : https://prove2.me/theorems/10693356-3153-5335-875a-e187e1f346cf
-- title:
--   Nilpotent Flat: r Tensor injective of flat base Change
-- statement:
--   The Nilpotent Flat construction uses the r Tensor injective of flat base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L13-L36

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

theorem GlobalTheory.NilpotentFlat.rTensor_injective_of_flat_baseChange {A C M N' N : Type} [CommRing A] [CommRing C]
    [Algebra A C] [AddCommGroup M] [Module A M] [Module.Flat C (C ⊗[A] M)]
    [AddCommGroup N'] [AddCommGroup N] [Module C N'] [Module C N] [Module A N'] [Module A N]
    [IsScalarTower A C N'] [IsScalarTower A C N] (ι : N' →ₗ[C] N) (hι : Injective ι) :
    Injective ((ι.restrictScalars A).rTensor M) := by sorry
