-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.hk_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:56:37.011134+00:00
-- url     : https://prove2.me/submissions/a631ccb1-50ef-407e-b472-bdc9837ac587

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_55.hex_06.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_rep_uniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
variable {Γ : Subgroup SL(2, ℤ)} {α : Matrix (Fin 2) (Fin 2) ℤ} {ι : Type} {δ : ι → Matrix (Fin 2) (Fin 2) ℤ}
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution [Fintype ι] (w : ℕ) (hD : IsDCReps Γ α δ) (hα : α.det ≠ 0) (z : Γ → ℂ[X]) (γ : Γ)
    (π : Equiv.Perm ι) (g : ι → Γ) (hg : ∀ i, δ i * mat γ = mat (g i) * δ (π i)) :
    hk Γ w δ z γ = ∑ i, slP w (δ (π i)) (z (g i)) := by
  have hex : ∃ π : Equiv.Perm ι, ∀ i, ∃ γ' : Γ, δ i * mat γ = mat γ' * δ (π i) :=
    ⟨π, fun i => ⟨g i, hg i⟩⟩
  rw [hk, LinearMap.pi_apply, dif_pos hex, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  have e := ((hex.choose_spec i).choose_spec).symm.trans (hg i)
  obtain ⟨h1, h2⟩ := rep_uniq hD hα e
  rw [h2, h1]
end GlobalTheory.HeckeFamilyMatrices.HkC
