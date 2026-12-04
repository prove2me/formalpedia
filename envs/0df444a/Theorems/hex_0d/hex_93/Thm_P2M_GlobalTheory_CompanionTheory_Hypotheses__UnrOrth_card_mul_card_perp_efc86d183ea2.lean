-- Prove2me | Theorems.hex_0d.hex_93.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_mul_card_perp_efc86d183ea2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_mul_card_perp_efc86d183ea2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:03.434919+00:00
-- url     : https://prove2.me/theorems/0d937b4b-1b2c-5aea-8605-a0255bc5ff08
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth card mul card perp efc86d183ea2: P2 M Global Theory Companion Theory Hypotheses  Unr Orth card mul card perp efc86d183ea2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth card mul card perp efc86d183ea2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth card mul card perp efc86d183ea2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L435-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L435-L449

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_mul_card_perp_efc86d183ea2 (n : ℕ) [NeZero n] {Q P : Type} [AddCommGroup Q] [Module (ZMod n) Q]
    [AddCommGroup P] [Module (ZMod n) P] [Finite P]
    (B : Q →ₗ[ZMod n] Module.Dual (ZMod n) P) (hB : Function.Bijective B)
    (U : Submodule (ZMod n) P) :
    Nat.card U * Nat.card (U.dualAnnihilator.comap B) = Nat.card P := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«card_mul_card_perp» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_mul_card_perp_efc86d183ea2
