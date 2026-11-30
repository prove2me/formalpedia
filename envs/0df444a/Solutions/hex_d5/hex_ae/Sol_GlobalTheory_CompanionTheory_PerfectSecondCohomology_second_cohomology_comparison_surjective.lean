-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.second_cohomology_comparison_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:30:06.226475+00:00
-- url     : https://prove2.me/submissions/6b1a54db-7389-4111-8eac-7a03ebf74a3e

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_28.hex_ce.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_Phi2_one
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_cup
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_46.hex_f2.Thm_GlobalTheory_Cris_IsMor_pullCohomologyTwo_cup
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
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
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution (m : BC F F') {X : Type} [AddCommGroup X] [Module R X] (q : X →ₗ[R] Z2 F)
    (hcup : ∀ a b, ∃ x, H2.mk F (q x) = cup F a b) (e : k ⊗[R] H1 F ≃ₗ[k] H1 F')
    (he : ∀ c, e (1 ⊗ₜ c) = m.coef.pull1 c) (hW : Wedge F') (c : H2 F') :
    ∃ s : k ⊗[R] X, Phi2 m ((H2.mk F ∘ₗ q).lTensor k s) = c := by
  let f : k ⊗[R] X →ₗ[k] H2 F' := Phi2 m ∘ₗ (H2.mk F ∘ₗ q).baseChange k
  have hf : ∀ s, f s = Phi2 m ((H2.mk F ∘ₗ q).lTensor k s) := fun s ↦ rfl
  have key0 : ∀ (l l' : k) (a b : H1 F), cup F' (e (l ⊗ₜ a)) (e (l' ⊗ₜ b)) ∈ LinearMap.range f := by
    intro l l' a b
    obtain ⟨x, hx⟩ := hcup a b
    have h1 : ∀ (l : k) (a : H1 F), e (l ⊗ₜ a) = l • m.coef.pull1 a := fun l a ↦ by
      rw [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    rw [h1, h1, map_smul, map_smul, LinearMap.smul_apply, ← m.coef.pullCohomologyTwo_cup, ← hx, ← Phi2_one]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨1 ⊗ₜ x, ?_⟩)
    simp [hf]
  have key : ∀ a b : H1 F', cup F' a b ∈ LinearMap.range f := by
    intro a b
    obtain ⟨ta, rfl⟩ := e.surjective a
    obtain ⟨tb, rfl⟩ := e.surjective b
    induction ta using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hu hv
    | tmul l a =>
      induction tb using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
      | tmul l' b => exact key0 l l' a b
  obtain ⟨E, hE⟩ := hW
  have hall : (⊤ : Submodule k (⋀[k]^2 (H1 F'))) ≤ (LinearMap.range f).comap E.toLinearMap := by
    rw [← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hv : v = ![v 0, v 1] := by
      funext i; fin_cases i <;> rfl
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
    rw [hv, hE]
    exact key _ _
  obtain ⟨s, hs⟩ := hall (Submodule.mem_top (x := E.symm c))
  exact ⟨s, by rw [← hf, hs]; simp⟩
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
