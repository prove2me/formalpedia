-- Prove2me | Theorems.hex_34.hex_70.Thm_GlobalTheory_CompanionTheory_ThetaAvg_exists_avg
-- name    : GlobalTheory.CompanionTheory.ThetaAvg.exists_avg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:06.380516+00:00
-- url     : https://prove2.me/theorems/347080ac-1e60-50da-a9a4-516daf315bc7
-- title:
--   Theta Avg: exists avg
-- statement:
--   The Theta Avg construction uses the exists avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L295-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L295-L433

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAvg

theorem GlobalTheory.CompanionTheory.ThetaAvg.exists_avg {F : Type} [Field F] {A : Type} [CommRing A] [Algebra F A] {κ : Type} [Fintype κ]
    [Invertible (2 : A)] [TopologicalSpace A] [IsTopologicalRing A] {ψ : AddChar A ℂ} (hc : Continuous ψ)
    (hψ : ∀ x, ‖ψ x‖ = 1) (htriv : ∀ a : F, ψ (algebraMap F A a) = 1)
    (hann : ∀ x : A, (∀ a : F, ψ (x * algebraMap F A a) = 1) → ∃ b : F, x = algebraMap F A b)
    (hcl : IsClosed ((algebraMap F A).range.toAddSubgroup : Set A)) {D₀ : Set A} (hD₀ : IsCompact D₀)
    (hD₀' : ∀ x, ∃ k : F, x - algebraMap F A k ∈ D₀) (Sp : Submodule ℂ ((κ → A) → ℂ)) (θ : ((κ → A) → ℂ) →ₗ[ℂ] ℂ)
    (hpres : ∀ w, ∀ Φ ∈ Sp, schr ψ w Φ ∈ Sp)
    (hrat : ∀ w : (κ → F) × (κ → F), ∀ Φ ∈ Sp, θ (schr ψ (emb A w) Φ) = θ Φ)
    (hcont : ∀ Φ ∈ Sp, Continuous fun w => θ (schr ψ w Φ)) (L : Submodule F ((κ → F) × (κ → F)))
    (hL : ∀ w ∈ L, ∀ w' ∈ L, w.1 ⬝ᵥ w'.2 = w'.1 ⬝ᵥ w.2) :
    ∃ l : ((κ → A) → ℂ) →ₗ[ℂ] ℂ,
      (∃ D, IsCompact D ∧ ∀ Φ ∈ Sp, ∀ B : ℝ, (∀ w ∈ D, ‖θ (schr ψ w Φ)‖ ≤ B) → ‖l Φ‖ ≤ B) ∧
      ((∀ Φ ∈ Sp, l Φ = 0) → ∀ Φ ∈ Sp, θ Φ = 0) ∧
      (∀ y ∈ Submodule.span A (emb A '' (L : Set ((κ → F) × (κ → F)))), ∀ Φ ∈ Sp, l (schr ψ y Φ) = l Φ) ∧
      ∀ (s : ((κ → F) × (κ → F)) ≃ₗ[F] ((κ → F) × (κ → F))) (sA : ((κ → A) × (κ → A)) →ₗ[A] ((κ → A) × (κ → A)))
        (T : Module.End ℂ ((κ → A) → ℂ)) (a : ℂ), (∀ w, sA (emb A w) = emb A (s w)) → (∀ w, s w ∈ L ↔ w ∈ L) →
        (∀ Φ ∈ Sp, T Φ ∈ Sp) → (∀ w, ∀ Φ ∈ Sp, T (schr ψ w Φ) = schr ψ (sA w) (T Φ)) →
        (∀ Φ ∈ Sp, θ (T Φ) = a * θ Φ) → ∀ Φ ∈ Sp, l (T Φ) = a * l Φ := by sorry
