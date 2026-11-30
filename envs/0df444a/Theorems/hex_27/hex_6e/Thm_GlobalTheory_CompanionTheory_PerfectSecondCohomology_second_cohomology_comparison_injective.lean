-- Prove2me | Theorems.hex_27.hex_6e.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_second_cohomology_comparison_injective
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.second_cohomology_comparison_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:06:29.723452+00:00
-- url     : https://prove2.me/theorems/276ef1dc-95cd-528d-93e5-f4aab4c52f84
-- title:
--   Perfect Second Cohomology: second cohomology comparison injective
-- statement:
--   The Perfect Second Cohomology construction uses the second cohomology comparison injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L429-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L429-L439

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
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
  {P₀ P₁ P₂ P₃ : Type} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₃] [Module R P₃]
  (a₀ : P₀ →ₗ[R] P₁) (a₁ : P₁ →ₗ[R] P₂) (a₂ : P₂ →ₗ[R] P₃)
  (ψ₁ : P₁ →ₗ[R] C1 F) (ψ₂ : P₂ →ₗ[R] C2 F) (ψ₃ : P₃ →ₗ[R] C3 F)
variable {k : Type} [CommRing k] [Algebra R k] {F' : C ⥤ CommAlgCat.{0} k}
variable [Finite C] [∀ T T' : C, Finite (T ⟶ T')]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.second_cohomology_comparison_injective (m : BC F F') (hc2 : ψ₂ ∘ₗ a₁ = d1 F ∘ₗ ψ₁) (hc3 : ψ₃ ∘ₗ a₂ = d2 F ∘ₗ ψ₂)
    (h21 : a₂ ∘ₗ a₁ = 0) (hθ : Function.Surjective (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3))
    (hq : ∀ x, a₂.lTensor k x = 0 → (∃ y, (d1 F).lTensor k y = ψ₂.lTensor k x) → ∃ y, a₁.lTensor k y = x)
    (hinj : Function.Injective ((LinearMap.ker a₂).subtype.lTensor k)) : Function.Injective (Phi2 m) := by sorry
