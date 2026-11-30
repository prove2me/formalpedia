-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.qIso_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:21.761647+00:00
-- url     : https://prove2.me/submissions/6ecd2724-8844-4b90-95c4-33d0c9ddb80e

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_ef.hex_1c.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_lid_lTensor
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
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution {R A₀ A₁ A₂ B₀ B₁ B₂ : Type} [CommRing R] [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂] [Module R A₀] [Module R A₁] [Module R A₂] [Module R B₀]
    [Module R B₁] [Module R B₂] (a₀ : A₀ →ₗ[R] A₁) (a₁ : A₁ →ₗ[R] A₂) (b₀ : B₀ →ₗ[R] B₁) (b₁ : B₁ →ₗ[R] B₂)
    (f : A₁ →ₗ[R] B₁) (h : QIsoAt (a₀.lTensor R) (a₁.lTensor R) (b₀.lTensor R) (b₁.lTensor R) (f.lTensor R)) :
    QIsoAt a₀ a₁ b₀ b₁ f := by
  refine ⟨fun x hx ⟨y, hy⟩ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h.1 (1 ⊗ₜ x) (by simp [hx]) ⟨1 ⊗ₜ y, by simp [hy]⟩
    refine ⟨TensorProduct.lid R A₀ u, ?_⟩
    rw [← lid_lTensor, hu]; simp
  · obtain ⟨x, y, h1, h2⟩ := h.2 (1 ⊗ₜ z) (by simp [hz])
    refine ⟨TensorProduct.lid R A₁ x, TensorProduct.lid R B₀ y, ?_, ?_⟩
    · rw [← lid_lTensor, h1, map_zero]
    · have := congrArg (TensorProduct.lid R B₁) h2
      rw [map_sub, lid_lTensor, lid_lTensor] at this
      simpa using this
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
