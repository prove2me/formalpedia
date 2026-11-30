-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.fibre1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:18.94014+00:00
-- url     : https://prove2.me/submissions/76675a6f-f21f-4a32-a44b-8ef1a97b0daf

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_b7.hex_13.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_fibre_generic
import Theorems.hex_6f.hex_bc.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep0
import Theorems.hex_80.hex_d0.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep1
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_rep2
import Theorems.hex_ad.hex_10.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_isOneCochain_diffZero
import Theorems.hex_79.hex_3e.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_isTwoCochain_diffOne
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_CatCoh_commAlgFunctorCocyclesOne_eq_ker
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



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
theorem _root_.solution (m : BC F F') (h10 : a₁ ∘ₗ a₀ = 0) (hc2 : ψ₂ ∘ₗ a₁ = d1 F ∘ₗ ψ₁)
    (e : k ⊗[R] H1 F ≃ₗ[k] H1 F') (he : ∀ c, e (1 ⊗ₜ c) = m.coef.pull1 c)
    (hs : Function.Surjective (H1.mk F ∘ₗ q1 a₁ ψ₁ ψ₂ hc2))
    (hq : ∀ x, a₁.lTensor k x = 0 → (∃ y, (d0 F).lTensor k y = ψ₁.lTensor k x) → ∃ y, a₀.lTensor k y = x)
    (x : k ⊗[R] P₁) (hx : a₁.lTensor k x = 0) :
    x ∈ LinearMap.range ((LinearMap.ker a₁).subtype.lTensor k) := by
  obtain ⟨e₀, he₀⟩ := rep0 m
  obtain ⟨e₁, he₁⟩ := rep1 m
  obtain ⟨e₂, he₂⟩ := rep2 m
  refine fibre_generic a₀ a₁ ψ₁ ψ₂ (d0 F) (d1 F) hc2 (d0 F') (d1 F') e₀ e₁ e₂ he₀ he₁ he₂ (isOneCochain_diffZero m) (isTwoCochain_diffOne m)
    (Z1 F) (Z1 F') (fun w hw ↦ by rw [commAlgFunctorCocyclesOne_eq_ker]; exact hw) (H1.mk F) (H1.mk F')
    (fun w hw ↦ H1.mk_eq_zero.1 hw) (fun z hz ↦ (m.coef.pullbackOneCocycle ⟨z, hz⟩).2) e.toLinearMap (fun z ↦ he _)
    (LinearMap.ker a₁) (LinearMap.range_le_ker_iff.2 h10) le_rfl (q1 a₁ ψ₁ ψ₂ hc2) (fun _ ↦ rfl)
    (fun c ↦ ?_) hq x hx
  obtain ⟨s, hs'⟩ := LinearMap.lTensor_surjective k hs (e.symm c)
  exact ⟨s, by simp [hs']⟩
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
