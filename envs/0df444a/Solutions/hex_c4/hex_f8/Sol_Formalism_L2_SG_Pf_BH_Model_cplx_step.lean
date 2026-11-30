-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Model.cplx_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:39:45.237169+00:00
-- url     : https://prove2.me/submissions/1d8a4205-0149-405f-8153-2a321a3be79e

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Theorems.hex_4e.hex_c4.Thm_Formalism_L2_SG_Pf_BH_Model_norm_sq_euclid
import Theorems.hex_93.hex_61.Thm_Formalism_L2_SG_Pf_BH_Model_euclid_prod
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
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Model
namespace Formalism.L2.SG.Pf.BH.Model
theorem _root_.solution (m : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w : ℂ, ∫⁻ x : EuclideanSpace ℝ (Fin m), F (2 * ‖w‖ ^ 2 + ‖x‖ ^ 2) =
      2⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin (2 + m)), F (‖z‖ ^ 2) := by
  set G : ℝ → ℝ≥0∞ := fun t => ∫⁻ x : EuclideanSpace ℝ (Fin m), F (t + ‖x‖ ^ 2) with hG
  have hGm : Measurable G := by
    have : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) => F (p.1 + ‖p.2‖ ^ 2) := hF.comp (by fun_prop)
    exact this.lintegral_prod_right'

  have hs : (Real.sqrt 2) ≠ 0 := by positivity
  have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hs
  have e1 : ∀ w : ℂ, 2 * ‖w‖ ^ 2 = ‖(Real.sqrt 2) • w‖ ^ 2 := by
    intro w; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have step1 : ∫⁻ w : ℂ, G (2 * ‖w‖ ^ 2) = 2⁻¹ * ∫⁻ w : ℂ, G (‖w‖ ^ 2) := by
    simp_rw [e1]
    have hmeas : Measurable fun w : ℂ => G (‖w‖ ^ 2) := hGm.comp (by fun_prop)
    rw [← lintegral_map hmeas (by fun_prop : Measurable fun w : ℂ => (Real.sqrt 2) • w), hmap,
      lintegral_smul_measure, Complex.finrank_real_complex]
    congr 1
    rw [show Real.sqrt 2 ^ 2 = 2 by rw [Real.sq_sqrt (by norm_num)]]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp

  have step2 : ∫⁻ w : ℂ, G (‖w‖ ^ 2) = ∫⁻ y : EuclideanSpace ℝ (Fin 2), G (‖y‖ ^ 2) := by
    have h1 := Complex.volume_preserving_equiv_pi
    have h2 := PiLp.volume_preserving_ofLp (Fin 2)
    have he2 : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 2 → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
    calc ∫⁻ w : ℂ, G (‖w‖ ^ 2) = ∫⁻ w : ℂ, G (sqs (Complex.measurableEquivPi w)) := by
          refine lintegral_congr fun w => ?_
          congr 1
          rw [Complex.measurableEquivPi_apply, sqs, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
          simp; ring
      _ = ∫⁻ p : Fin 2 → ℝ, G (sqs p) :=
          h1.lintegral_comp_emb Complex.measurableEquivPi.measurableEmbedding (fun p => G (sqs p))
      _ = ∫⁻ y : EuclideanSpace ℝ (Fin 2), G (sqs (WithLp.ofLp y)) :=
          (h2.lintegral_comp_emb he2 (fun p => G (sqs p))).symm
      _ = ∫⁻ y : EuclideanSpace ℝ (Fin 2), G (‖y‖ ^ 2) := by
          refine lintegral_congr fun y => ?_
          rw [norm_sq_euclid]; rfl
  have hmain : ∫⁻ w : ℂ, ∫⁻ x : EuclideanSpace ℝ (Fin m), F (2 * ‖w‖ ^ 2 + ‖x‖ ^ 2) = ∫⁻ w : ℂ, G (2 * ‖w‖ ^ 2) := rfl
  rw [hmain, step1, step2]
  congr 1
  exact euclid_prod 2 m F hF
end Formalism.L2.SG.Pf.BH.Model
