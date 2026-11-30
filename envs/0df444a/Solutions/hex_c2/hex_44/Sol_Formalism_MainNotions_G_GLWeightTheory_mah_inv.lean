-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:08.563172+00:00
-- url     : https://prove2.me/submissions/ff65b407-ada6-4945-951d-45df125008a4

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_13.hex_29.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_add
import Theorems.hex_eb.hex_d4.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_weaken
import Theorems.hex_c7.hex_16.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_val
import Theorems.hex_68.hex_e8.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_of_vals
import Theorems.hex_7c.hex_ac.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unit
import Theorems.hex_aa.hex_64.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_padicGe_pow
import Theorems.hex_75.hex_a6.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_neg
import Theorems.hex_b0.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_pow
import Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_sum
import Theorems.hex_fb.hex_9e.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_geom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_f8.hex_f7.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_add
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono
import Theorems.hex_1e.hex_5f.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mul
import Theorems.hex_c0.hex_f6.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_neg
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {θ : ℝ} (hθ : 0 < θ) {u : ℕ → ℚ} (hu : Dec p θ θ u) :
    Dec p θ θ (fun n => (1 + u n)⁻¹ - 1) := by
  intro N
  have hval : ∀ n, PadicGe p (u n) θ := mah_val hθ.le hu
  have hdec : (fun n => (1 + u n)⁻¹ - 1) =
      (fun n => ∑ i ∈ range (N + 1), ((-u) ^ (i + 1)) n) + fun n => (-u n) ^ (N + 2) * (1 + u n)⁻¹ := by
    ext n
    simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply]
    exact mah_geom (u n) (mah_unit hθ (hval n)).1 N
  rw [hdec, mah_add]
  refine padicGe_add ?_ ?_
  · refine mah_dec_sum (range (N + 1)) (fun i => (-u) ^ (i + 1)) (fun i _ => ?_) N
    refine mah_dec_weaken (mah_dec_pow hθ.le (mah_dec_neg hu) (i + 1)) le_rfl ?_
    push_cast
    have : 0 ≤ (i : ℝ) * θ := by positivity
    linarith
  · refine mah_of_vals N _ fun n => ?_
    have h1 := mah_padicGe_pow (padicGe_neg (hval n)) (N + 2)
    have h2 : PadicGe p ((1 + u n)⁻¹) 0 := by
      right
      rw [padicValRat.inv, (mah_unit hθ (hval n)).2]
      simp
    refine padicGe_mono (padicGe_mul h1 h2) ?_
    push_cast
    linarith
end Formalism.MainNotions.G.GLWeightTheory
