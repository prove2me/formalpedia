-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.ker_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:48:30.318065+00:00
-- url     : https://prove2.me/submissions/2df045b5-f846-48fe-8d02-a5f04810cd52

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
variable {R : Type} [CommRing R] {A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution [Module.Projective R A₂] (b : A₁ →ₗ[R] A₂) (h0 : LinearMap.ker b ≤ LinearMap.ker b)
    (r : A₂ →ₗ[R] A₁ ⧸ LinearMap.ker b) (hr : r ∘ₗ (LinearMap.ker b).liftQ b h0 = LinearMap.id) :
    ∃ ρ : A₁ →ₗ[R] LinearMap.ker b, ρ ∘ₗ (LinearMap.ker b).subtype = LinearMap.id := by
  have : Module.Projective R (A₁ ⧸ LinearMap.ker b) :=
    Module.Projective.of_split ((LinearMap.ker b).liftQ b h0) r hr
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (LinearMap.ker b).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  have hmem : ∀ x, (LinearMap.id - t ∘ₗ (LinearMap.ker b).mkQ : A₁ →ₗ[R] A₁) x ∈ LinearMap.ker b := fun x ↦ by
    have := LinearMap.congr_fun ht ((LinearMap.ker b).mkQ x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    refine (Submodule.Quotient.mk_eq_zero (LinearMap.ker b)).1 ?_
    have h2 : Submodule.Quotient.mk (p := LinearMap.ker b) ((LinearMap.id - t ∘ₗ (LinearMap.ker b).mkQ : A₁ →ₗ[R] A₁) x) =
        (LinearMap.ker b).mkQ x - (LinearMap.ker b).mkQ (t ((LinearMap.ker b).mkQ x)) := rfl
    rw [h2, this, sub_self]
  refine ⟨LinearMap.codRestrict _ _ hmem, LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  have : (LinearMap.ker b).mkQ x = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hx
  simp [this]
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
