-- Prove2me | Theorems.hex_15.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_rho_eq_pow_26935f0703ca
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_rho_eq_pow_26935f0703ca
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:31:32.921949+00:00
-- url     : https://prove2.me/theorems/15eb6883-9112-5a88-a2ea-4444aec96414
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth rho eq pow 26935f0703ca: P2 M Global Theory Companion Theory Hypotheses  Unr Orth rho eq pow 26935f0703ca
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth rho eq pow 26935f0703ca construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth rho eq pow 26935f0703ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L106-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L106-L150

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
  {I : Subgroup D} {φ : D}
variable {rho : Representation R D M}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_rho_eq_pow_26935f0703ca (hc : ContAction rho) (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : ∀ σ ∈ I, rho σ = 1) {N : ℕ} [NeZero N] (d : D →* Multiplicative (ZMod N))
    (hd : IsOpen (d.ker : Set D)) (hdI : ∀ σ ∈ I, d σ = 1)
    (hdφ : d φ = Multiplicative.ofAdd 1) (hN : rho φ ^ N = 1) (g : D) :
    rho g = rho φ ^ deg d g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«rho_eq_pow» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_rho_eq_pow_26935f0703ca
