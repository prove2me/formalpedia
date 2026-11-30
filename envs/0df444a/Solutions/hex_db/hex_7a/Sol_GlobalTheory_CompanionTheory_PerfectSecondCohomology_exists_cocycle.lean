-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.exists_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:48:07.811544+00:00
-- url     : https://prove2.me/submissions/73d7afd9-21a3-4d00-9941-751b0f81d639

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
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
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k]
  {D₀ D₁ D₂ E₀ E₁ E₂ Hh Hh' X : Type}
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  [AddCommGroup E₀] [Module k E₀] [AddCommGroup E₁] [Module k E₁] [AddCommGroup E₂] [Module k E₂]
  [AddCommGroup Hh] [Module R Hh] [AddCommGroup Hh'] [Module k Hh'] [AddCommGroup X] [Module R X]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution (Z : Submodule R D₁) (Z' : Submodule k E₁) (mk : Z →ₗ[R] Hh) (mk' : Z' →ₗ[k] Hh')
    {c : D₁ → E₁} (e : k ⊗[R] D₁ ≃ₗ[k] E₁) (he : ∀ a, e (1 ⊗ₜ a) = c a) (hz : ∀ z ∈ Z, c z ∈ Z')
    (Φ : k ⊗[R] Hh →ₗ[k] Hh') (hΦ : ∀ z : Z, Φ (1 ⊗ₜ mk z) = mk' ⟨c z, hz z z.2⟩) (q : X →ₗ[R] Z)
    (v : k ⊗[R] X) :
    ∃ w : Z', w.1 = e ((Z.subtype ∘ₗ q).lTensor k v) ∧ mk' w = Φ ((mk ∘ₗ q).lTensor k v) := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b ha hb =>
    obtain ⟨w, h1, h2⟩ := ha
    obtain ⟨w', h1', h2'⟩ := hb
    exact ⟨w + w', by simp [h1, h1'], by simp [h2, h2']⟩
  | tmul l x =>
    refine ⟨l • ⟨c (q x), hz _ (q x).2⟩, ?_, ?_⟩
    · have h1 : l ⊗ₜ[R] (Z.subtype ∘ₗ q) x = l • ((1 : k) ⊗ₜ[R] (q x).1) := by simp [TensorProduct.smul_tmul']
      rw [LinearMap.lTensor_tmul, h1, map_smul, he]; rfl
    · have h1 : l ⊗ₜ[R] (mk ∘ₗ q) x = l • ((1 : k) ⊗ₜ[R] mk (q x)) := by simp [TensorProduct.smul_tmul']
      rw [LinearMap.lTensor_tmul, h1, map_smul, map_smul, hΦ]
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
