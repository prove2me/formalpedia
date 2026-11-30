-- Prove2me | solution 1 for GlobalTheory.Amp.Iwa.exists_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:43:40.31125+00:00
-- url     : https://prove2.me/submissions/f5dd70d7-a392-4abe-a031-1aa64195b55f

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
import Theorems.hex_2f.hex_47.Thm_GlobalTheory_Amp_Iwa_exists_iso
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Iwa
open Rad
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type} [Fintype ι]
  [DecidableEq ι]
namespace GlobalTheory.Amp.Iwa
theorem _root_.solution (H : E →ₗ[ℂ] E) (hH : ∀ x, H (H x) = x) (hadj : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y))
    (c u : ι → E) (hc : Orthonormal ℂ c) (hu : Orthonormal ℂ u)
    (hci : ∀ a b, inner ℂ (c a) (H (c b)) = 0) (hui : ∀ a b, inner ℂ (u a) (H (u b)) = 0) :
    ∃ U : E →ₗ[ℂ] E, (∀ x, H (U x) = U x) ∧ (∀ x, U (H x) = U x) ∧
      (∀ x y, inner ℂ (U x) (U y) = inner ℂ (x + H x) (y + H y)) ∧ ∀ a, U (c a) = u a + H (u a) := by
  let S : Submodule ℂ E := LinearMap.ker (H - LinearMap.id)
  have hS : ∀ x, x ∈ S ↔ H x = x := fun x => by simp [S, sub_eq_zero]
  let P : E →ₗ[ℂ] S := (LinearMap.id + H).codRestrict S fun x => by
    rw [hS]; simp [hH, add_comm]
  have hP : ∀ x, (P x : E) = x + H x := fun x => rfl
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : s * s * 2 = 1 := by
    simp only [s]; rw [← mul_inv, h2]; norm_num
  have hs' : (starRingEnd ℂ) s = s := by simp [s]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hO : ∀ w : ι → E, Orthonormal ℂ w → (∀ a b, inner ℂ (w a) (H (w b)) = 0) →
      Orthonormal ℂ fun a => s • P (w a) := by
    intro w hw hwi
    rw [orthonormal_iff_ite] at hw ⊢
    intro a b
    rw [inner_smul_left, inner_smul_right, hs', Submodule.coe_inner, hP, hP]
    simp only [inner_add_left, inner_add_right, hadj, hH, hw, hwi]
    split_ifs
    · linear_combination hs
    · ring
  obtain ⟨U, hU⟩ := exists_iso _ _ (hO c hc hci) (hO u hu hui)
  refine ⟨S.subtype ∘ₗ U.toLinearEquiv.toLinearMap ∘ₗ P, fun x => (hS _).1 (U (P x)).2, fun x => ?_,
    fun x y => ?_, fun a => ?_⟩
  · have : P (H x) = P x := Subtype.ext (by rw [hP, hP, hH, add_comm])
    show ((U (P (H x)) : S) : E) = (U (P x) : S)
    rw [this]
  · show inner ℂ ((U (P x) : S) : E) ((U (P y) : S) : E) = _
    rw [← Submodule.coe_inner, U.inner_map_map, Submodule.coe_inner, hP, hP]
  · show ((U (P (c a)) : S) : E) = _
    have := hU a
    rw [map_smul] at this
    rw [smul_right_injective _ hs0 this, hP]
end GlobalTheory.Amp.Iwa
