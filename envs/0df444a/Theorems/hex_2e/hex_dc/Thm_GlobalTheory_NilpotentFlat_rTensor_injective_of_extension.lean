-- Prove2me | Theorems.hex_2e.hex_dc.Thm_GlobalTheory_NilpotentFlat_rTensor_injective_of_extension
-- name    : GlobalTheory.NilpotentFlat.rTensor_injective_of_extension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:54.507804+00:00
-- url     : https://prove2.me/theorems/2edc6e43-8e06-4d3a-ad63-0e392c0b990d
-- title:
--   Nilpotent Flat: r Tensor injective of extension
-- statement:
--   The Nilpotent Flat construction uses the r Tensor injective of extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L65-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L65-L82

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

theorem GlobalTheory.NilpotentFlat.rTensor_injective_of_extension {K L : Type} [AddCommGroup K] [Module B K]
    [AddCommGroup L] [Module B L] [Module.Flat B L] (i : K →ₗ[B] L)
    {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂]
    [AddCommGroup N₃] [Module B N₃] (g₁ : N₁ →ₗ[B] N₂) (g₂ : N₂ →ₗ[B] N₃)
    (hg : Exact g₁ g₂) (hg₁ : Injective g₁) (hg₂ : Surjective g₂)
    (h₁ : Injective (i.rTensor N₁)) (h₃ : Injective (i.rTensor N₃)) :
    Injective (i.rTensor N₂) := by sorry
