-- Prove2me | Theorems.hex_3a.hex_d7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_nsmul_eq_zero__686d4358bc0a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_nsmul_eq_zero__686d4358bc0a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:19.16779+00:00
-- url     : https://prove2.me/theorems/3ad73522-0313-5ff9-988f-748de3796653
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth nsmul eq zero  686d4358bc0a: P2 M Global Theory Companion Theory Hypotheses  Unr Orth nsmul eq zero  686d4358bc0a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth nsmul eq zero  686d4358bc0a construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth nsmul eq zero  686d4358bc0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L490-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L490-L491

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
variable {n : ℕ} [NeZero n] {D M : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [AddCommGroup M] [Module (ZMod n) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_nsmul_eq_zero__686d4358bc0a {X : Type*} [AddCommGroup X] [Module (ZMod n) X] (x : X) : n • x = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«nsmul_eq_zero'» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_nsmul_eq_zero__686d4358bc0a
