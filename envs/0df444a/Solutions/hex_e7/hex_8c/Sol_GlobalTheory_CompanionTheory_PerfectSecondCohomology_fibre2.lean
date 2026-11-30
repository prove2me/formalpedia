-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.fibre2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:22.957696+00:00
-- url     : https://prove2.me/submissions/43d06020-5415-497b-8524-328447451c6e

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_b7.hex_13.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_fibre_generic
import Theorems.hex_80.hex_d0.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep1
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep2
import Theorems.hex_65.hex_20.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep3
import Theorems.hex_79.hex_3e.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_isTwoCochain_diffOne
import Theorems.hex_86.hex_0f.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_cochain_map_degree_three_d2
import Theorems.hex_28.hex_ce.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_Phi2_one
import Theorems.hex_d5.hex_ae.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_second_cohomology_comparison_surjective
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup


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
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution (m : BC F F') (hc2 : ψ₂ ∘ₗ a₁ = d1 F ∘ₗ ψ₁) (hc3 : ψ₃ ∘ₗ a₂ = d2 F ∘ₗ ψ₂)
    (e : k ⊗[R] H1 F ≃ₗ[k] H1 F') (he : ∀ c, e (1 ⊗ₜ c) = m.coef.pull1 c) (hW : Wedge F')
    (S : Submodule R P₂) (haS : LinearMap.range a₁ ≤ S) (hSb : S ≤ LinearMap.ker a₂)
    (hcup : ∀ a b, ∃ x : S, H2.mk F (q2 a₂ ψ₂ ψ₃ hc3 (Submodule.inclusion hSb x)) = cup F a b)
    (hq : ∀ x, a₂.lTensor k x = 0 → (∃ y, (d1 F).lTensor k y = ψ₂.lTensor k x) → ∃ y, a₁.lTensor k y = x)
    (x : k ⊗[R] P₂) (hx : a₂.lTensor k x = 0) : x ∈ LinearMap.range (S.subtype.lTensor k) := by
  obtain ⟨e₁, he₁⟩ := rep1 m
  obtain ⟨e₂, he₂⟩ := rep2 m
  obtain ⟨e₃, he₃⟩ := rep3 m
  exact fibre_generic a₁ a₂ ψ₂ ψ₃ (d1 F) (d2 F) hc3 (d1 F') (d2 F') e₁ e₂ e₃ he₁ he₂ he₃ (isTwoCochain_diffOne m) (cochain_map_degree_three_d2 m)
    (Z2 F) (Z2 F') (fun w hw ↦ (mem_Z2_iff F' w).2 hw) (H2.mk F) (H2.mk F')
    (fun w hw ↦ H2.mk_eq_zero.1 hw) (fun z hz ↦ (m.coef.pullbackTwoCocycle ⟨z, hz⟩).2) (Phi2 m) (fun z ↦ Phi2_one m _)
    S haS hSb (q2 a₂ ψ₂ ψ₃ hc3 ∘ₗ Submodule.inclusion hSb) (fun _ ↦ rfl)
    (second_cohomology_comparison_surjective m _ hcup e he hW) hq x hx
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
