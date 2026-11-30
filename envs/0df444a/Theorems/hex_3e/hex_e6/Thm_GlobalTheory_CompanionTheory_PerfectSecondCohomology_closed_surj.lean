-- Prove2me | Theorems.hex_3e.hex_e6.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_closed_surj
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.closed_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:05:56.854139+00:00
-- url     : https://prove2.me/theorems/3ee69e92-6427-5da1-9bd1-da91e984b104
-- title:
--   Perfect Second Cohomology: closed surj
-- statement:
--   The Perfect Second Cohomology construction uses the closed surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L173-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L173-L191

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k]
  {D₀ D₁ D₂ E₀ E₁ E₂ Hh Hh' X : Type}
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  [AddCommGroup E₀] [Module k E₀] [AddCommGroup E₁] [Module k E₁] [AddCommGroup E₂] [Module k E₂]
  [AddCommGroup Hh] [Module R Hh] [AddCommGroup Hh'] [Module k Hh'] [AddCommGroup X] [Module R X]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.closed_surj (d : D₀ →ₗ[R] D₁) (d' : D₁ →ₗ[R] D₂) (δ : E₀ →ₗ[k] E₁) (δ' : E₁ →ₗ[k] E₂)
    {c₀ : D₀ → E₀} {c₁ : D₁ → E₁} {c₂ : D₂ → E₂}
    (e₀ : k ⊗[R] D₀ ≃ₗ[k] E₀) (e₁ : k ⊗[R] D₁ ≃ₗ[k] E₁) (e₂ : k ⊗[R] D₂ ≃ₗ[k] E₂)
    (he₀ : ∀ a, e₀ (1 ⊗ₜ a) = c₀ a) (he₁ : ∀ a, e₁ (1 ⊗ₜ a) = c₁ a) (he₂ : ∀ a, e₂ (1 ⊗ₜ a) = c₂ a)
    (hd : ∀ a, c₁ (d a) = δ (c₀ a)) (hd' : ∀ a, c₂ (d' a) = δ' (c₁ a))
    (Z : Submodule R D₁) (Z' : Submodule k E₁) (hZ' : ∀ w, δ' w = 0 → w ∈ Z')
    (mk : Z →ₗ[R] Hh) (mk' : Z' →ₗ[k] Hh') (hmk' : ∀ w : Z', mk' w = 0 → ∃ y, δ y = w.1)
    (hz : ∀ z ∈ Z, c₁ z ∈ Z') (Φ : k ⊗[R] Hh →ₗ[k] Hh') (hΦ : ∀ z : Z, Φ (1 ⊗ₜ mk z) = mk' ⟨c₁ z, hz z z.2⟩)
    (q : X →ₗ[R] Z) (hsurj : ∀ c : Hh', ∃ s : k ⊗[R] X, Φ ((mk ∘ₗ q).lTensor k s) = c)
    (z : k ⊗[R] D₁) (hz0 : d'.lTensor k z = 0) :
    ∃ (s : k ⊗[R] X) (y : k ⊗[R] D₀), (Z.subtype ∘ₗ q).lTensor k s - z = d.lTensor k y := by sorry
