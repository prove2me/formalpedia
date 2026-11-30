-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.sq_le_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:48:02.358712+00:00
-- url     : https://prove2.me/submissions/1a61cd88-1524-417a-a20f-7bf55b444ee7

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_80.hex_e4.Thm_GlobalTheory_SgInf_IsomBound_eucl_sub_le
import Theorems.hex_98.hex_13.Thm_GlobalTheory_SgInf_IsomBound_star_dot_self
import Theorems.hex_b7.hex_d8.Thm_GlobalTheory_SgInf_IsomBound_eucl_mulVec_of_unitary
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_SgInf_IsomBound_herm_fam_mulVec
import Theorems.hex_e2.hex_61.Thm_GlobalTheory_SgInf_IsomBound_herm_swap
import Theorems.hex_4e.hex_a8.Thm_GlobalTheory_SgInf_IsomBound_eucl_proj_le
import Theorems.hex_82.hex_7e.Thm_GlobalTheory_SgInf_IsomBound_sq_le_of_pos
import Theorems.hex_4d.hex_77.Thm_GlobalTheory_SgInf_IsomBound_herm_sub_proj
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
variable [DecidableEq ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hH2 : H * H = 1)
    (b' : ι → Fin n → ℂ) (Ti : Matrix ι ι ℂ) (hTi : gram H b' * Ti = 1)
    (hpos : ∀ y, (∀ i, herm H y (b' i) = 0) → 0 ≤ (herm H y y).re)
    (β : ℝ) (hβ : 0 ≤ β) (hb' : ∀ i, eucl (b' i) ≤ β) (v : Fin n → ℂ) (hv : ∀ i, herm H v (b' i) = 0) :
    eucl v ^ 2 ≤ (1 + (∑ i, ∑ j, ‖Ti i j‖) * β ^ 2) ^ 2 * (herm H v v).re := by
  have hH' : Hᴴ * H = 1 := by rw [hH, hH2]
  set N := ∑ i, ∑ j, ‖Ti i j‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  set u' := H *ᵥ v with hu'
  set w := u' - proj H b' Ti u' with hw
  refine sq_le_of_pos hH hH2 b' hpos v w hv (herm_sub_proj hTi u') ?_ _ (by positivity) ?_
  · have e : herm H (u' - proj H b' Ti u') v = herm H u' v - herm H (proj H b' Ti u') v := by
      simp only [herm, mulVec_sub, dotProduct_sub]
    rw [hw, e, proj, herm_fam_mulVec,
      Finset.sum_eq_zero fun i _ => by rw [herm_swap hH, hv i, star_zero, zero_mul], sub_zero]
    unfold herm
    rw [hu', mulVec_mulVec, hH2, one_mulVec, star_dot_self]
  · refine (eucl_sub_le _ _).trans ?_
    have h1 : eucl u' = eucl v := eucl_mulVec_of_unitary hH' v
    have h2 := eucl_proj_le hH' b' b' Ti β β hβ hb' hb' u'
    rw [h1] at h2 ⊢
    have h2' : eucl (proj H b' Ti u') ≤ β * (N * (β * eucl v)) := h2
    have e : β * (N * (β * eucl v)) = N * β ^ 2 * eucl v := by ring
    linarith
end GlobalTheory.SgInf.IsomBound
