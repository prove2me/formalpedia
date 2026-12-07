-- Prove2me | Theorems.hex_0a.hex_30.Thm_GlobalTheory_CompanionTheory_ThetaAvg_exists_mean
-- name    : GlobalTheory.CompanionTheory.ThetaAvg.exists_mean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:42.873085+00:00
-- url     : https://prove2.me/theorems/0a30c28f-e514-51c8-a3fd-990f1adf0e35
-- title:
--   Theta Avg: exists mean
-- statement:
--   The Theta Avg construction uses the exists mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L25-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L25-L116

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

theorem GlobalTheory.CompanionTheory.ThetaAvg.exists_mean {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (Γ : AddSubgroup G)
    (hΓ : IsClosed (Γ : Set G)) {D : Set G} (hD : IsCompact D) (hDΓ : ∀ x, ∃ γ ∈ Γ, x - γ ∈ D) :
    ∃ M : (G → ℂ) →ₗ[ℂ] ℂ,
      (∀ f, IsPer Γ f → ∀ B : ℝ, (∀ x ∈ D, ‖f x‖ ≤ B) → ‖M f‖ ≤ B) ∧
      (∀ f, IsPer Γ f → ∀ y, M (fun x => f (x + y)) = M f) ∧
      (∀ σ : G →+ G, Continuous σ → Function.Surjective σ → (∀ γ ∈ Γ, σ γ ∈ Γ) →
        ∀ f, IsPer Γ f → M (fun x => f (σ x)) = M f) ∧
      ∀ S : Set (G → ℂ), (∀ a ∈ S, IsPer Γ a) → 1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (∀ a ∈ S, star a ∈ S) →
        (∀ x y, (∀ a ∈ S, a x = a y) → -x + y ∈ Γ) → ∀ f, IsPer Γ f → (∀ a ∈ S, M (a * f) = 0) → f = 0 := by sorry
