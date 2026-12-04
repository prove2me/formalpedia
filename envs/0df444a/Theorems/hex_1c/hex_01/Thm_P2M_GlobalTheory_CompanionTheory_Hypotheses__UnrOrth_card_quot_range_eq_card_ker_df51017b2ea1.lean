-- Prove2me | Theorems.hex_1c.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_quot_range_eq_card_ker_df51017b2ea1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_quot_range_eq_card_ker_df51017b2ea1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:40.585162+00:00
-- url     : https://prove2.me/theorems/1c011437-a6c2-5642-b65a-d14c6c02f32e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth card quot range eq card ker df51017b2ea1: P2 M Global Theory Companion Theory Hypotheses  Unr Orth card quot range eq card ker df51017b2ea1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth card quot range eq card ker df51017b2ea1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth card quot range eq card ker df51017b2ea1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L228-L236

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
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D} {rho : Representation R D M}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_quot_range_eq_card_ker_df51017b2ea1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite M] (u : M →ₗ[R] M) :
    Nat.card (M ⧸ LinearMap.range u) = Nat.card (LinearMap.ker u) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«card_quot_range_eq_card_ker» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_quot_range_eq_card_ker_df51017b2ea1
