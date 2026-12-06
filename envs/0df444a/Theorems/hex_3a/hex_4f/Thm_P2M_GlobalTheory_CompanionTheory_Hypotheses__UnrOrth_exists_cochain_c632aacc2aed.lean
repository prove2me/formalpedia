-- Prove2me | Theorems.hex_3a.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_cochain_c632aacc2aed
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_cochain_c632aacc2aed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:00.890433+00:00
-- url     : https://prove2.me/theorems/3a4f07bf-6052-5ed7-b9fd-28ccc524a9e6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists cochain c632aacc2aed: P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists cochain c632aacc2aed
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists cochain c632aacc2aed construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists cochain c632aacc2aed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L358-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L358-L421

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
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup P] [Module R P]
variable [TopologicalSpace M₁] [DiscreteTopology M₁] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [TopologicalSpace P] [DiscreteTopology P] [Finite M₁] [Finite M₂] [Finite P]
  {I : Subgroup D} {φ : D}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_cochain_c632aacc2aed {rho₁ : Representation R D M₁} {rho₂ : Representation R D M₂}
    {rhoP : Representation R D P} (b : M₁ →ₗ[R] M₂ →ₗ[R] P)
    (hbe : ∀ g x y, b (rho₁ g x) (rho₂ g y) = rhoP g (b x y))
    {n : ℕ} (hn0 : 0 < n) (hn₁ : ∀ m : M₁, n • m = 0) (hn₂ : ∀ m : M₂, n • m = 0)
    (hnP : ∀ m : P, n • m = 0)
    (hc₁ : ContAction rho₁) (hc₂ : ContAction rho₂) (hcP : ContAction rhoP)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hdeg : ∀ N : ℕ, 0 < N → ∃ d : D →* Multiplicative (ZMod N), IsOpen (d.ker : Set D) ∧
      (∀ σ ∈ I, d σ = 1) ∧ d φ = Multiplicative.ofAdd 1)
    (hI₁ : ∀ σ ∈ I, rho₁ σ = 1) (hI₂ : ∀ σ ∈ I, rho₂ σ = 1) (hIP : ∀ σ ∈ I, rhoP σ = 1)
    (z₁ : Z1 rho₁) (z₂ : Z1 rho₂) (h₁ : ∀ σ ∈ I, z₁.1 σ = 0) (h₂ : ∀ σ ∈ I, z₂.1 σ = 0) :
    ∃ c : D → P, Continuous c ∧
      ∀ g h, rhoP g (c h) - c (g * h) + c g = b (z₁.1 g) (rho₂ g (z₂.1 h)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«exists_cochain» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_cochain_c632aacc2aed
