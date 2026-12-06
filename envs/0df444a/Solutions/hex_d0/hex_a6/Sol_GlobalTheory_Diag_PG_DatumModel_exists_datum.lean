-- Prove2me | solution 1 for GlobalTheory.Diag.PG.DatumModel.exists_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:11.853394+00:00
-- url     : https://prove2.me/submissions/9323ccac-954b-4374-81d4-c8da8b2c49b9

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_Diag_PG_Model_place_rows
import Theorems.hex_38.hex_10.Thm_GlobalTheory_Diag_PG_Model_rcd_rows
import Theorems.hex_7c.hex_d9.Thm_GlobalTheory_Diag_PG_Model_gam_gt
import Theorems.hex_1d.hex_3c.Thm_GlobalTheory_Diag_PG_DatumModel_thresh_of_small
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_Diag_PG_Inhab_exists_host_level
import Theorems.hex_39.hex_4a.Thm_GlobalTheory_Diag_PG_Inhab_large
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_Diag_PG_Inhab_rankNums_of_rankVal
import Theorems.hex_db.hex_39.Thm_GlobalTheory_Diag_PG_Inhab_rd_bounds
import Theorems.hex_5d.hex_8c.Thm_GlobalTheory_Diag_PG_TopsCoset_card_eq
import Theorems.hex_00.hex_ca.Thm_GlobalTheory_Diag_PG_TopsCoset_succ_le
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_Diag_PG_Wit_gam_gt
import Theorems.hex_d2.hex_8e.Thm_GlobalTheory_Diag_PG_Wit_place_rows
import Theorems.hex_1c.hex_c6.Thm_GlobalTheory_Diag_PG_Wit_rcd_datum
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_Diag_PG_Wit_rcd_rows
import Theorems.hex_83.hex_35.Thm_GlobalTheory_Diag_PG_exists_labels_relabelRec
import Theorems.hex_0f.hex_de.Thm_GlobalTheory_Diag_PG_glob_relabelRec
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_Diag_PG_nodes_relabelRec
import Theorems.hex_47.hex_32.Thm_GlobalTheory_Diag_PG_oneScaleDatum_relabelRec
import Theorems.hex_bb.hex_94.Thm_GlobalTheory_Diag_PG_topsCoset_withTops
import Theorems.hex_b6.hex_a2.Thm_GlobalTheory_Diag_PG_two_m_le_two_pow
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_29.hex_09.Thm_GlobalTheory_EX_exists_ranks_cyclic_frame
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_bd.hex_63.Thm_GlobalTheory_MemLoc_localGap_nonempty
import Theorems.hex_68.hex_89.Thm_GlobalTheory_Mem_RayNo_Rel_symm
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_2e.hex_64.Thm_UpperTheory_Host_cyclic_two_power_frame_facts
import Theorems.hex_5a.hex_fe.Thm_UpperTheory_Top_PairGood_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab
set_option maxHeartbeats 1600000
namespace GlobalTheory.Diag.PG.DatumModel
theorem _root_.solution (eps CD CG : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hCD : 0 ≤ CD) (hCG : 0 < CG) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ (D : D7) (eta : ℝ) (J : ℕ), J + 1 ≤ D.R.e ∧ D.host.TT.card = 2 ^ (D.R.e - J) ∧
      Glob D x eps CD 9 1 ∧ Nodes D x eps ∧ OneScaleDatum D x eps eta J ∧ Labels D x eps CG := by
  obtain ⟨x1, hb⟩ := rank_basic_bounds eps h0 h1
  obtain ⟨x2, hl⟩ := large eps (1000 + 9 * CD) h0 (by linarith)
  obtain ⟨x3, hN⟩ := rankNums_of_rankVal eps CD h0 h1 hCD
  obtain ⟨x4, hR⟩ := exists_ranks_cyclic_frame eps h0 h1
  obtain ⟨x5, hH⟩ := exists_host_level eps h0 h1
  refine ⟨max (max x1 x2) (max x3 (max x4 x5)), fun x hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3, hx4, hx5⟩ := hx
  obtain ⟨h6, hlog, hK, hy, hpw, ab⟩ := hl x hx2
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  obtain ⟨s, rfl, rfl⟩ : ∃ s : Scale, s.x = x ∧ s.eps = eps := ⟨⟨x, eps, by linarith, h0, h1, 1, le_rfl⟩, rfl, rfl⟩
  obtain ⟨R, hV, he, hφ⟩ := hR s rfl hx4
  obtain ⟨bf, bm, br, kr, -, bL, scaledRowVectorOperator, -, -, -, -, -, bt0, bt, bN, -, -⟩ := hb s R rfl hx1 hV
  obtain ⟨D1, D2, nums⟩ := hN s R rfl hx3 hV
  obtain ⟨H, T, π, Tp, Tl, Tne, pK, pn, pc, hg, ht, tt, t2, lw, ⟨-, sp⟩, rd, gw, T1, T2⟩ := hH s R rfl hx5 hV he hφ
  clear hb hl hN hR hH
  unfold Scale.L at bL scaledRowVectorOperator
  have mono : ∀ {a b : ℝ}, a ≤ b → s.x ^ a ≤ s.x ^ b := fun h => Real.rpow_le_rpow_of_exponent_le hx1' h
  obtain ⟨Del, hDel⟩ : ∃ Del, Del = delOf s.x s.eps CD R := ⟨_, rfl⟩
  rw [← hDel] at D1 D2 nums
  obtain ⟨h, h1', h2'⟩ : ∃ h : ℕ, s.x ^ (402 : ℝ) ≤ h ∧ (h : ℝ) ≤ 2 * s.x ^ (402 : ℝ) := by
    have := Nat.ceil_lt_add_one (a := s.x ^ (402 : ℝ)) (by positivity)
    have := Real.one_le_rpow hx1' (z := 402) (by norm_num)
    exact ⟨_, Nat.le_ceil _, by linarith⟩
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have bk : (R.k : ℝ) ≤ s.x ^ (5 : ℝ) := le_trans (by exact_mod_cast kr) br
  have hth : R.t + 3 ≤ 2 * h := by
    have a1 := ab 0 402 3 (by norm_num) (by linarith)
    have a2 : s.x ^ (401 : ℝ) ≤ s.x ^ (402 : ℝ) := mono (by norm_num)
    rw [Real.rpow_zero] at a1
    have : (R.t : ℝ) + 3 ≤ 2 * h := by linarith
    exact_mod_cast this
  have hkD : 4 * (R.k : ℝ) * Del ≤ Real.exp (s.x ^ (s.eps / 10)) := by
    have a1 := ab (5 + (9 * CD + 1)) (9 * CD + 7) 4 (by norm_num) (by linarith)
    rw [Real.rpow_add hx0, ← mul_assoc] at a1
    refine le_trans (le_trans ?_ a1) (hpw _ (by linarith))
    gcongr
  have hm0 : (0 : ℝ) < R.m := by exact_mod_cast (by omega : 0 < R.m)
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) h1'
  have heta : 2 * (R.m : ℝ) * h ≤ Real.exp (s.x ^ (s.eps / 10)) := by
    have a1 := ab (1 + 402) 404 4 (by norm_num) (by linarith)
    rw [Real.rpow_add hx0, Real.rpow_one] at a1
    have a2 : (R.m : ℝ) * h ≤ s.x * (2 * s.x ^ (402 : ℝ)) := by gcongr
    have a3 := hpw 404 (by linarith)
    linarith
  have yp : ∀ n : ℕ, (s.x ^ (s.eps / 10)) ^ n = s.x ^ (s.eps / 10 * n) := fun n => (Real.rpow_mul_natCast hx0.le _ _).symm
  have hL : s.x ^ s.eps = (s.x ^ (s.eps / 10)) ^ 10 := by rw [yp]; congr 1; push_cast; ring
  have X3 : (s.x ^ (s.eps / 10)) ^ 3 ≤ s.x ^ (s.eps / 3) := by rw [yp]; exact mono (by push_cast; linarith)
  have X4 : s.x ^ (s.eps / 3) ≤ (s.x ^ (s.eps / 10)) ^ 4 := by rw [yp]; exact mono (by push_cast; linarith)
  have LinearSubstitution : s.x ^ (s.eps / 2) ≤ (s.x ^ (s.eps / 10)) ^ 5 := by rw [yp]; exact mono (by push_cast; linarith)
  have hhalf : s.x ^ (s.eps / 3) ≤ s.x ^ s.eps / 2 := by
    have := ab (s.eps / 3) s.eps 2 (by norm_num) (by linarith); linarith
  have h10 : s.x ^ (s.eps / 10) ≤ s.x ^ (s.eps / 3) := mono (by linarith)
  have hexp : Real.exp (s.x ^ (s.eps / 10)) ≤ Real.exp (s.x ^ s.eps / 2) := Real.exp_le_exp.2 (by linarith)
  have N : Wit.Num R s.x s.eps Del h := by
    refine ⟨D1, hth, hx1', hhalf, ?_, ?_, heta.trans hexp, hkD.trans hexp, ?_⟩
    · refine (ab _ 6 4 (by norm_num) (by linarith)).trans ((hpw 6 (by linarith)).trans ?_)
      exact Real.exp_le_exp.2 (mono (by linarith))
    · have a1 := ab (5 + 1) 7 2 (by norm_num) (by linarith)
      rw [Real.rpow_add hx0, Real.rpow_one, ← mul_assoc] at a1
      refine le_trans (le_trans ?_ a1) ((hpw 7 (by linarith)).trans hexp)
      gcongr
    · rw [Real.log_le_iff_le_exp (by positivity)]
      exact heta.trans (Real.exp_le_exp.2 (mono (by linarith)))
  haveI : Fact T.Prime := ⟨Tp⟩
  obtain ⟨r1, -⟩ := rd_bounds H
  have rn := nums _ (Real.log_le_log two_pos r1) rd
  let H' := withTops H (Nat.log 2 R.m) 0
  have hJ : TopsCoset H' (Nat.log 2 R.m) := topsCoset_withTops H 0
  let A : Wit.Arith H' := ⟨T, Tp, hg, ⟨ht.cond, ht.bb, ht.jac⟩, Tl, Tne, π, pK, pn, pc⟩
  obtain ⟨G⟩ := GlobalTheory.MemLoc.localGap_nonempty H'
  have hG := Wit.gam_gt R hCG (Real.rpow_pos_of_pos hx0 s.eps)
  let D := Wit.rcd H' A G N _ hG
  obtain ⟨s1, s2⟩ := Wit.rcd_rows H' A G N _ hG
  obtain ⟨-, -, g, c, f⟩ := Wit.place_rows D N rfl s1 s2
  obtain ⟨o, n, ev, di⟩ := Wit.rcd_datum H' A G N _ hG hJ (two_m_le_two_pow H' rn.mf)
  have e : ((D.s.Del : ℚ) : ℝ) = (Del : ℝ) := by
    show (((Del : ℕ) : ℚ) : ℝ) = _
    push_cast; rfl
  have gl : Glob D s.x s.eps CD 9 1 := by
    refine ⟨?_, r1, gw, fun _ => ⟨T1, T2⟩, fun τ j hj => ?_, c, f⟩
    · rw [e]; exact rn
    · rw [g τ j hj]
      show s.x ^ (s.eps / 100) * (R.r : ℝ) ^ 19 * (R.f : ℝ) ^ 5 * s.x ^ s.eps ≤ _
      have a1 : (R.r : ℝ) ^ 19 ≤ s.x ^ ((5 : ℝ) * (19 : ℕ)) := by rw [Real.rpow_mul_natCast hx0.le]; gcongr
      have a2 : (R.f : ℝ) ^ 5 ≤ s.x ^ ((3 : ℝ) * (5 : ℕ)) := by rw [Real.rpow_mul_natCast hx0.le]; gcongr
      have a3 : s.x ^ (s.eps / 100 + 5 * (19 : ℕ) + 3 * (5 : ℕ) + s.eps) ≤ s.x ^ (402 : ℝ) := mono (by push_cast; linarith)
      rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0] at a3
      refine le_trans (le_trans ?_ a3) (by linarith)
      gcongr
  have th : Thresholds D s.x s.eps (2 * (R.m : ℝ) * h) := by
    unfold Thresholds
    rw [e]
    refine thresh_of_small (by linarith) hy X3 X4 hL ?_ (hpw _ (by linarith)) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (bf.trans (hpw _ (by linarith))) (bk.trans (hpw _ (by linarith)))
      (bN.trans (hpw _ (by linarith))) hkD heta ?_ ?_
    · have := hpw 1 (by linarith); rwa [Real.rpow_one] at this
    · have a1 := (Real.log_le_iff_le_exp (by linarith)).1 (rd.trans LinearSubstitution)
      show H.rdE / 2 ≤ _
      linarith
    · have a1 := ab (11 / 2) 377 2 (by norm_num) (by linarith)
      have a2 : R.t < H.d := by
        have c1 := H.qd_big.2
        have c2 : 1 ≤ R.r := by unfold Ranks.r; omega
        have c3 : 4 * R.t * 1 ≤ 4 * R.t * R.r := Nat.mul_le_mul_left _ c2
        omega
      have a3 : (R.t : ℝ) < H.d := by exact_mod_cast a2
      show _ < (H.d : ℝ)
      linarith
  have lv : LiveLabels D s.x s.eps CG := ⟨sp, hCG, fun u => Real.log_exp _⟩
  obtain ⟨Lw, hw, lab⟩ := exists_labels_relabelRec lv
  have hJe := hJ.succ_le (two_m_le_two_pow H' rn.mf)
  have hcard : H'.TT.card = 2 ^ (R.e - Nat.log 2 R.m) := by
    have hn : R.n = 2 ^ R.e := (UpperTheory.Host.cyclic_two_power_frame_facts hφ).2.2
    rw [hJ.card_eq (by omega), hn, Nat.pow_div (by omega) (by norm_num)]
  exact ⟨relabelRec D Lw hw, 2 * (R.m : ℝ) * h, Nat.log 2 R.m, hJe, hcard, glob_relabelRec.2 gl,
    nodes_relabelRec.2 n, oneScaleDatum_relabelRec.2 ⟨o, hJ, ev, th, di⟩, lab⟩
end GlobalTheory.Diag.PG.DatumModel
