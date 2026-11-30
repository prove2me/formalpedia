-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.semi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:31.542039+00:00
-- url     : https://prove2.me/submissions/86978238-bcb0-4261-b6c1-4e765c468760

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
theorem _root_.solution {K : Type} [Field K] [NumberField K] {i : ℕ} {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    (ρ : 𝓞 K →+* k) (Λ : Submodule ℤ (Fin i → K))
    (hΛ : ∀ (μ : 𝓞 K) v, v ∈ Λ → algebraMap (𝓞 K) K μ • v ∈ Λ) (τ : Λ →+ W)
    (hτ : ∀ (μ : 𝓞 K) (φ ψ : Λ), (ψ : Fin i → K) = algebraMap (𝓞 K) K μ • (φ : Fin i → K) → τ ψ = ρ μ • τ φ)
    {ι : Type} [Fintype ι] (y : ι → 𝓞 K) (q : ι → Λ) (v : Λ)
    (hv : (v : Fin i → K) = ∑ j, algebraMap (𝓞 K) K (y j) • (q j : Fin i → K)) :
    τ v = ∑ j, ρ (y j) • τ (q j) := by
  have : v = ∑ j, (⟨algebraMap (𝓞 K) K (y j) • (q j : Fin i → K), hΛ _ _ (q j).2⟩ : Λ) := by
    apply Subtype.ext
    rw [hv]
    simp
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun j _ => hτ _ _ _ rfl
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
