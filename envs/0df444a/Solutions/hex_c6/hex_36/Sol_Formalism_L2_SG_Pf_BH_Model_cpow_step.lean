-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Model.cpow_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:39.85972+00:00
-- url     : https://prove2.me/submissions/1cbcc4e3-90af-4fc3-a803-a53ff6e1eb01

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Theorems.hex_61.hex_68.Thm_Formalism_L2_SG_Pf_BH_Model_euclid_cast
import Theorems.hex_c4.hex_f8.Thm_Formalism_L2_SG_Pf_BH_Model_cplx_step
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
theorem _root_.solution (r : ℕ) : ∀ (m : ℕ) (F : ℝ → ℝ≥0∞), Measurable F →
    ∫⁻ u : Fin r → ℂ, ∫⁻ x : EuclideanSpace ℝ (Fin m), F (2 * ∑ a, ‖u a‖ ^ 2 + ‖x‖ ^ 2) =
      (2 ^ r)⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin (2 * r + m)), F (‖z‖ ^ 2) := by
  induction r with
  | zero =>
    intro m F hF
    rw [MeasureTheory.volume_pi, Measure.pi_of_empty, lintegral_dirac]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, pow_zero, inv_one, one_mul]
    exact euclid_cast m (2 * 0 + m) (by ring) F
  | succ r ih =>
    intro m F hF
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => (volume : Measure ℂ)) 0
    have hmeasH : Measurable fun u : Fin (r + 1) → ℂ =>
        ∫⁻ x : EuclideanSpace ℝ (Fin m), F (2 * ∑ a, ‖u a‖ ^ 2 + ‖x‖ ^ 2) := by
      have : Measurable fun p : (Fin (r + 1) → ℂ) × EuclideanSpace ℝ (Fin m) =>
          F (2 * ∑ a, ‖p.1 a‖ ^ 2 + ‖p.2‖ ^ 2) := hF.comp (by fun_prop)
      exact this.lintegral_prod_right'
    rw [MeasureTheory.volume_pi, ← hp.symm.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm.measurableEmbedding]
    have hsplit : ∀ p : ℂ × (Fin r → ℂ), ∑ a, ‖(MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm p a‖ ^ 2 =
        ‖p.1‖ ^ 2 + ∑ a, ‖p.2 a‖ ^ 2 := by
      intro p
      rw [Fin.sum_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNth_zero']
    simp_rw [hsplit]
    rw [lintegral_prod _ ?meas]
    · have inner : ∀ w : ℂ, ∫⁻ u' : Fin r → ℂ, ∫⁻ x : EuclideanSpace ℝ (Fin m),
          F (2 * (‖w‖ ^ 2 + ∑ a, ‖u' a‖ ^ 2) + ‖x‖ ^ 2) ∂volume ∂(Measure.pi fun _ => volume) =
          (2 ^ r)⁻¹ * ∫⁻ z : EuclideanSpace ℝ (Fin (2 * r + m)), F (2 * ‖w‖ ^ 2 + ‖z‖ ^ 2) := by
        intro w
        have := ih m (fun t => F (2 * ‖w‖ ^ 2 + t)) (hF.comp (by fun_prop))
        rw [← MeasureTheory.volume_pi]
        rw [← this]
        refine lintegral_congr fun u' => lintegral_congr fun x => ?_
        congr 1; ring
      simp_rw [inner]
      rw [lintegral_const_mul' _ _ (by simp), cplx_step (2 * r + m) F hF,
        euclid_cast (2 + (2 * r + m)) (2 * (r + 1) + m) (by ring) F, ← mul_assoc, pow_succ,
        ENNReal.mul_inv (by simp) (by simp)]
    · have : Measurable fun q : (ℂ × (Fin r → ℂ)) × EuclideanSpace ℝ (Fin m) =>
          F (2 * (‖q.1.1‖ ^ 2 + ∑ a, ‖q.1.2 a‖ ^ 2) + ‖q.2‖ ^ 2) := hF.comp (by fun_prop)
      exact this.lintegral_prod_right'.aemeasurable
end Formalism.L2.SG.Pf.BH.Model
