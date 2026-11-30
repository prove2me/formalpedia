-- Prove2me | solution 1 for Formalism.MainNotions.N.parX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:18:40.904359+00:00
-- url     : https://prove2.me/submissions/d4e5dd6e-7606-4897-970a-62b28850a240

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_04.hex_55.Thm_Formalism_MainNotions_N_ev_pow
import Theorems.hex_ad.hex_70.Thm_Formalism_MainNotions_N_combined_tail_le
import Theorems.hex_6c.hex_57.Thm_Formalism_MainNotions_N_eps_pos
import Theorems.hex_4c.hex_79.Thm_Formalism_MainNotions_N_eps_lt
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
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


section
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
private theorem fam_ez_pos {eps : ℝ} (Fm : FamP eps) : 0 < Fm.ez := by
  obtain ⟨i⟩ := Fm.Ix_zero
  have h := (Fm.L 0 i).sc.ez_pos
  unfold Scale.ez at h
  rw [Fm.L_eps, Fm.L_J] at h
  exact h
private theorem fam_ez_le {eps : ℝ} (Fm : FamP eps) : Fm.ez ≤ eps := by
  obtain ⟨i⟩ := Fm.Ix_zero
  have hJ := (Fm.L 0 i).sc.one_le_J
  rw [Fm.L_J] at hJ
  show eps / Fm.J ≤ eps
  exact div_le_self (eps_pos Fm).le hJ
end Formalism.MainNotions.N
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : Formalism.MainNotions.ArithmeticCylinders.ParX Fm := by
  intro C c o hc ho
  have heps := eps_pos Fm
  have heps1 := eps_lt Fm
  have hez := fam_ez_pos Fm
  have hez1 := fam_ez_le Fm
  have e1 := ev_pow (4 * |C| * 128) 29 4 eps (Fm.ez / 7) (by norm_num) heps (by linarith)
  have e2 := ev_pow (4 * |C| * 4) 6 1 (Fm.ez / 5 - Fm.ez / 100) (Fm.ez / 7) one_pos (by linarith) (by linarith)
  have e3 := ev_pow (4 * |C| * 2) 5 (Real.log (16 / 15)) 1 (Fm.ez / 7) (Real.log_pos (by norm_num)) one_pos
    (by linarith)
  have e4 := ev_pow (4 * |C| * 1) 0 (c / 3) 1 (Fm.ez / 7) (by positivity) one_pos (by linarith)
  have eo : ∀ᶠ x in atTop, |o x| ≤ 1 / 16 := by
    have := ho.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16))
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨x0, h0⟩ := (e1.and (e2.and (e3.and (e4.and (eo.and
    ((eventually_gt_atTop Fm.x1).and (eventually_ge_atTop 2))))))).exists_forall_of_atTop
  refine ⟨x0, fun x hx i => ?_⟩
  obtain ⟨a1, a2, a3, a4, ao, hx1, hx2⟩ := h0 x hx
  have hX := Fm.L_x x i hx1
  have hE := Fm.L_eps x i
  have hbr := combined_tail_le (Fm.L x i) (Fm.sizes x hx1 i) c (o x) hc ao (by rw [hX]; exact hx2)
  rw [hX, hE, Fm.L_ez x i] at hbr
  obtain ⟨hnn, hle⟩ := hbr
  calc C * Formalism.MainNotions.ArithmeticCylinders.br2 (Fm.D x i) c (o x) ≤ |C| * Formalism.MainNotions.ArithmeticCylinders.br2 (Fm.D x i) c (o x) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hnn
    _ ≤ |C| * _ := mul_le_mul_of_nonneg_left hle (abs_nonneg C)
    _ ≤ Real.exp (-(x ^ (Fm.ez / 7))) := by linarith
end Formalism.MainNotions.N
