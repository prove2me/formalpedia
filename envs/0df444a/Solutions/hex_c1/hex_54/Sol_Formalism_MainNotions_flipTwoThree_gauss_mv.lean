-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.gauss_mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:47:07.725207+00:00
-- url     : https://prove2.me/submissions/64ca872f-eec2-4879-b22c-212a405d72eb

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_dc.hex_1c.Thm_Formalism_MainNotions_flipTwoThree_normSq_at_zero_le_circle_mean
import Theorems.hex_f9.hex_0c.Thm_Formalism_MainNotions_flipTwoThree_rot_mp
import Theorems.hex_df.hex_99.Thm_Formalism_MainNotions_flipTwoThree_rho_cont
import Theorems.hex_33.hex_77.Thm_Formalism_MainNotions_flipTwoThree_rho_rot
import Theorems.hex_3c.hex_7f.Thm_Formalism_MainNotions_flipTwoThree_rho_mass
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (F : (Gx D i → ℂ) → ℂ) (hF : Differentiable ℂ F) :
    ENNReal.ofReal (‖F 0‖ ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal (‖F w‖ ^ 2) * ENNReal.ofReal (rho D i s w) ∂(dz D i s) := by
  have hFc := hF.continuous
  have hρc := rho_cont D i s
  have hρm : Measurable fun w => ENNReal.ofReal (rho D i s w) := hρc.measurable.ennreal_ofReal
  have hhm : Measurable fun w => ENNReal.ofReal (‖F w‖ ^ 2) * ENNReal.ofReal (rho D i s w) :=
    ((hFc.norm.pow 2).measurable.ennreal_ofReal).mul hρm
  have hRc : Continuous fun p : (Gx D i → ℂ) × ℝ => F (fun g => cexp ((p.2 : ℂ) * I) * p.1 g) :=
    hFc.comp (continuous_pi fun g => by fun_prop)
  calc ENNReal.ofReal (‖F 0‖ ^ 2)
      = ∫⁻ w, ENNReal.ofReal (‖F 0‖ ^ 2) * ENNReal.ofReal (rho D i s w) ∂(dz D i s) := by
        rw [lintegral_const_mul _ hρm, rho_mass, mul_one]
    _ ≤ ∫⁻ w, (∫⁻ θ : ℝ, ENNReal.ofReal (‖F (fun g => cexp ((θ : ℂ) * I) * w g)‖ ^ 2) ∂mu1) *
          ENNReal.ofReal (rho D i s w) ∂(dz D i s) := by
        refine lintegral_mono fun w => mul_le_mul_left ?_ _
        have h := normSq_at_zero_le_circle_mean (fun t => F (fun g => t * w g)) (hF.comp (differentiable_pi.2 fun g => by fun_prop))
        have h0 : (fun g => (0 : ℂ) * w g) = (0 : Gx D i → ℂ) := by funext g; simp
        simp only [h0] at h
        exact h
    _ = ∫⁻ w, ∫⁻ θ : ℝ, ENNReal.ofReal (‖F (fun g => cexp ((θ : ℂ) * I) * w g)‖ ^ 2) *
          ENNReal.ofReal (rho D i s w) ∂mu1 ∂(dz D i s) := by
        refine lintegral_congr fun w => ?_
        rw [lintegral_mul_const]
        exact (((hRc.comp (Continuous.prodMk_right w)).norm.pow 2).measurable.ennreal_ofReal)
    _ = ∫⁻ θ : ℝ, ∫⁻ w, ENNReal.ofReal (‖F (fun g => cexp ((θ : ℂ) * I) * w g)‖ ^ 2) *
          ENNReal.ofReal (rho D i s w) ∂(dz D i s) ∂mu1 := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact ((hRc.norm.pow 2).measurable.ennreal_ofReal).mul (hρm.comp measurable_fst)
    _ = ∫⁻ _θ : ℝ, ∫⁻ w, ENNReal.ofReal (‖F w‖ ^ 2) * ENNReal.ofReal (rho D i s w) ∂(dz D i s) ∂mu1 := by
        refine lintegral_congr fun θ => ?_
        have e : (fun w : Gx D i → ℂ => ENNReal.ofReal (‖F (fun g => cexp ((θ : ℂ) * I) * w g)‖ ^ 2) *
            ENNReal.ofReal (rho D i s w)) =
            fun w => (fun w' => ENNReal.ofReal (‖F w'‖ ^ 2) * ENNReal.ofReal (rho D i s w'))
              (fun g => cexp ((θ : ℂ) * I) * w g) := by
          funext w; simp only [rho_rot]
        rw [e]
        unfold dz
        rw [lintegral_smul_measure, lintegral_smul_measure, (rot_mp (Gx D i) θ).lintegral_comp hhm]
    _ = ∫⁻ w, ENNReal.ofReal (‖F w‖ ^ 2) * ENNReal.ofReal (rho D i s w) ∂(dz D i s) := by
        rw [lintegral_const, measure_univ, mul_one]
end Formalism.MainNotions.flipTwoThree
