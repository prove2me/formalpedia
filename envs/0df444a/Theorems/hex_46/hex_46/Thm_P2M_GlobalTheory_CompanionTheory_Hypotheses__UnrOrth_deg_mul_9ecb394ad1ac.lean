-- Prove2me | Theorems.hex_46.hex_46.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_mul_9ecb394ad1ac
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_mul_9ecb394ad1ac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:31.576669+00:00
-- url     : https://prove2.me/theorems/464605c2-f9bf-50f7-a30d-632a48d95ce5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth deg mul 9ecb394ad1ac: P2 M Global Theory Companion Theory Hypotheses  Unr Orth deg mul 9ecb394ad1ac
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth deg mul 9ecb394ad1ac construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth deg mul 9ecb394ad1ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L49-L51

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
variable {D : Type*} [Group D] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_mul_9ecb394ad1ac [NeZero N] (d : D →* Multiplicative (ZMod N)) (g h : D) :
    deg d (g * h) = (deg d g + deg d h) % N := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«deg_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_mul_9ecb394ad1ac
