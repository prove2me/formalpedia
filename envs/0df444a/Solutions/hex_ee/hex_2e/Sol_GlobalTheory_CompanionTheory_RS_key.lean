-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:35.926698+00:00
-- url     : https://prove2.me/submissions/edd1bf84-3156-4bcd-9d84-eddca60d217e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RS
theorem _root_.solution {μ : Measure G2} {𝓕 : Set G2} [μ.IsMulLeftInvariant] (hfd : IsFundamentalDomain Gam 𝓕 μ)
    (T : G2 ≃ᵐ G2) (hT : MeasurePreserving T μ μ) (e : Gam ≃ Gam)
    (hs : ∀ (γ : Gam) x, T ((e γ : G2) * x) = (γ : G2) * T x) :
    (∀ F : G2 → ℝ≥0∞, LInv F → ∫⁻ g in 𝓕, F (T g) ∂μ = ∫⁻ g in 𝓕, F g ∂μ) ∧
    ∀ F : G2 → ℂ, LInv F → ∫ g in 𝓕, F (T g) ∂μ = ∫ g in 𝓕, F g ∂μ := by
  have hemb : MeasurableEmbedding T := T.measurableEmbedding
  have h𝓕' : IsFundamentalDomain Gam (T '' 𝓕) μ := hfd.image_of_equiv T.toEquiv (hT.symm T).quasiMeasurePreserving e (fun γ x => hs γ x)
  have hinv : ∀ {X : Type} (F : G2 → X), LInv F → ∀ (γ : Gam) (x : G2), F (γ • x) = F x := by
    intro X F hF γ x
    obtain ⟨γ0, hγ0⟩ := γ.2
    rw [Subgroup.smul_def, smul_eq_mul, ← hγ0]
    exact hF γ0 x
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · rw [hT.setLIntegral_comp_emb hemb F 𝓕]
    exact h𝓕'.setLIntegral_eq hfd F (hinv F hF)
  · rw [← hT.setIntegral_image_emb hemb F 𝓕]
    exact h𝓕'.setIntegral_eq hfd (hinv F hF)
end GlobalTheory.CompanionTheory.RS
