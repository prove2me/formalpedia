-- Prove2me | solution 1 for GlobalTheory.T.unfolding_integral_coset_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:10.620244+00:00
-- url     : https://prove2.me/submissions/1367c5e1-103b-49e3-ad05-fae2a5b411d8

import Mathlib
import Definitions.hex_e2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCosetRepresentatives
import Mathlib
import Definitions.hex_aa.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCosetRepresentativesStatement
import Theorems.hex_b1.hex_18.Thm_GlobalTheory_integral_tsum_cosetReps_eq_integral_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) [μ.IsMulLeftInvariant], (∀ g : G, Measurable (fun x => g * x)) →
    ∀ (Γ Q : Subgroup G), Countable Γ → Q ≤ Γ → ∀ (D₀ D : Set G), IsFundamentalDomain Γ D₀ μ → IsFundamentalDomain Q D μ →
    ∀ {ι : Type} [Countable ι] (γ : ι → G), (∀ i, γ i ∈ Γ) → (∀ δ ∈ Γ, ∃! i, δ * (γ i)⁻¹ ∈ Q) →
    ∀ f : G → ℂ, (∀ q ∈ Q, ∀ g, f (q * g) = f g) → IntegrableOn f D μ →
      ∫ g in D₀, ∑' i, f (γ i * g) ∂μ = ∫ g in D, f g ∂μ := by
  first | exact @GlobalTheory.integral_tsum_cosetReps_eq_integral_fundamentalDomain | exact GlobalTheory.integral_tsum_cosetReps_eq_integral_fundamentalDomain | (intros; apply GlobalTheory.integral_tsum_cosetReps_eq_integral_fundamentalDomain <;> assumption)
end _root_.GlobalTheory.T
