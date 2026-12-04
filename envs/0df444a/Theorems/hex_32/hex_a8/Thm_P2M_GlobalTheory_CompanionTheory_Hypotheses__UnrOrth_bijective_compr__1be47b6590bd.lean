-- Prove2me | Theorems.hex_32.hex_a8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_bijective_compr__1be47b6590bd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_bijective_compr__1be47b6590bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:36.676679+00:00
-- url     : https://prove2.me/theorems/32a85c1e-df44-5891-80d6-891c09791463
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth bijective compr  1be47b6590bd: P2 M Global Theory Companion Theory Hypotheses  Unr Orth bijective compr  1be47b6590bd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth bijective compr  1be47b6590bd construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth bijective compr  1be47b6590bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L482-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L482-L485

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_bijective_compr__1be47b6590bd {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (b : A →ₗ[R] B →ₗ[R] C)
    (j : C ≃ₗ[R] R) (h : Function.Bijective b) : Function.Bijective (b.compr₂ j.toLinearMap) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«bijective_compr₂» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_bijective_compr__1be47b6590bd
