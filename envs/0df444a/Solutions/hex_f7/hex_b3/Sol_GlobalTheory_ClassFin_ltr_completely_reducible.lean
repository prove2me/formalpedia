-- Prove2me | solution 1 for GlobalTheory.ClassFin.ltr_completely_reducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:26:13.659149+00:00
-- url     : https://prove2.me/submissions/e95675b0-9331-4406-95c8-66b7bf04b09f

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompletelyReducibleToMatrixIffIsSemisimpleRepresStatement
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationOfISupRangeEquivariantStatement
import Definitions.hex_d1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGroupHomRangeEqOfAutStableStatement
import Definitions.hex_ad.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebraStatement
import Definitions.hex_65.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompletelyReducibleKroneckerPowerTransposeStatement
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyTensorFormPropertiesStatement
import Definitions.hex_fb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyCompletelyReducible
import Theorems.hex_77.hex_c1.Thm_GlobalTheory_T_completelyReducible_kroneckerPower_transpose
import Theorems.hex_49.hex_7c.Thm_GlobalTheory_T_completelyReducible_toMatrix_iff_isSemisimpleRepresentation
import Theorems.hex_50.hex_30.Thm_GlobalTheory_T_exists_group_hom_range_eq_of_isPre
import Theorems.hex_ee.hex_52.Thm_GlobalTheory_T_isSemisimpleRepresentation_of_iSup_range_equivariant
import Theorems.hex_c2.hex_8d.Thm_GlobalTheory_T_leftTranslateMatrixPoly_tensorForm_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → SS Γ → ∀ U : Submodule ℂ (MvPolynomial (ι × ι) ℂ), (∀ g ∈ Γ, ∀ f ∈ U, ltr g f ∈ U) → ∃ U' : Submodule ℂ (MvPolynomial (ι × ι) ℂ), (∀ g ∈ Γ, ∀ f ∈ U', ltr g f ∈ U') ∧ IsCompl U U' := by
  intro ι _ _ Γ hΓ hss U hU
  obtain ⟨G, _, ρ, hρ⟩ := GlobalTheory.T.exists_group_hom_range_eq_of_isPre ι Γ hΓ
  have hs : ∀ n, (dualPowRep ρ n).IsSemisimpleRepresentation := by
    intro n
    rw [← GlobalTheory.T.completelyReducible_toMatrix_iff_isSemisimpleRepresentation (Fin n → ι) G _ (dualPowRep ρ n) (Pi.basisFun ℂ _)]
    have h := GlobalTheory.T.completelyReducible_kroneckerPower_transpose ι Γ hΓ hss n
    convert h using 1
    subst hρ
    ext M
    simp only [Set.mem_range, Set.mem_image, LinearMap.toMatrix_eq_toMatrix']
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨ρ g⁻¹, ⟨_, rfl⟩, (LinearMap.toMatrix'_toLin' _).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      change LinearMap.toMatrix' (Matrix.toLin' (tpow n (ρ g⁻¹⁻¹))ᵀ) = _
      rw [inv_inv, LinearMap.toMatrix'_toLin']
  choose p _ hp2 hp3 using (GlobalTheory.T.leftTranslateMatrixPoly_tensorForm_properties ι).2.2.2
  have hsemi : (ltrRep ρ).IsSemisimpleRepresentation := by
    refine GlobalTheory.T.isSemisimpleRepresentation_of_iSup_range_equivariant G _ (ltrRep ρ) (Σ n : ℕ, (Fin n → ι)) (fun j => (Fin j.1 → ι) → ℂ)
      (fun j => dualPowRep ρ j.1) (fun j => p j.1 j.2) (fun j => hs j.1) ?_ ?_
    · rintro ⟨n, b⟩ g v
      change p n b (Matrix.toLin' (tpow n (ρ g⁻¹))ᵀ v) = ltr (ρ g⁻¹) (p n b v)
      rw [hp2, Matrix.toLin'_apply, Matrix.mulVec_transpose]
    · rw [eq_top_iff]
      intro f _
      rw [← MvPolynomial.sum_homogeneousComponent f]
      refine Submodule.sum_mem _ fun n _ => ?_
      obtain ⟨l, hl⟩ := hp3 n _ (MvPolynomial.homogeneousComponent_isHomogeneous n f)
      rw [hl]
      refine Submodule.sum_mem _ fun b _ => ?_
      exact Submodule.mem_iSup_of_mem (⟨n, b⟩ : Σ n : ℕ, (Fin n → ι)) ⟨l b, rfl⟩
  let S : Subrepresentation (ltrRep ρ) :=
    ⟨U, fun g v hv => hU _ (hρ ▸ ⟨g⁻¹, rfl⟩) v hv⟩
  obtain ⟨S', hS'⟩ := hsemi.exists_isCompl S
  refine ⟨S'.toSubmodule, ?_, ?_⟩
  · rintro g hg f hf
    rw [← hρ] at hg
    obtain ⟨g, rfl⟩ := hg
    have := S'.apply_mem_toSubmodule g⁻¹ hf
    change ltr (ρ g⁻¹⁻¹) f ∈ _ at this
    rwa [inv_inv] at this
  · constructor
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule (disjoint_iff.1 hS'.1)
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule (codisjoint_iff.1 hS'.2)
end GlobalTheory.ClassFin
