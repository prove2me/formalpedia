-- Prove2me | solution 1 for GlobalTheory.EX.WinLow.scale_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:39.675303+00:00
-- url     : https://prove2.me/submissions/733b8cc9-f9a9-4def-8e0f-87d7deb4b07a

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_c6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostBoundsTwoMulRpowLogSqLe
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DimVRowPos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_97.hex_06.Thm_GlobalTheory_scale_poly_comparison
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset
namespace GlobalTheory.EX.WinLow
theorem _root_.solution (eps cD ch : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hcD : 0 ≤ cD) (hch : 0 ≤ ch) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R →
      s.x * (R.k * (4 * (Delv s cD : ℝ)) + (h0v s ch : ℝ)) ≤ s.w'' R.n ∧ s.w'' R.n ≤ s.b' ∧ 0 ≤ s.b' ∧ 3 * s.b' ≤ s.b ∧
      R.m * (h0v s ch : ℝ) + 2 ≤ s.b ∧ (R.k : ℝ) ≤ s.b ∧ 2 * s.b ≤ s.a ∧ (R.k : ℝ) ≤ s.x ^ (5 : ℝ) := by
  obtain ⟨x1, hx1⟩ := rank_basic_bounds eps h0 h1
  obtain ⟨x2, hx2⟩ := GlobalTheory.scale_poly_comparison eps (5 + cD + ch + 2) (1 / 2) h0 (by norm_num)
  refine ⟨max 12 (max x1 x2), fun s R he hx hR => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨h12, hxa, hxb⟩ := hx
  obtain ⟨hf, hm, hr, hkr, -⟩ := hx1 s R he hxa hR
  obtain ⟨-, -, -, c4, -, c6, -⟩ := hx2 s he hxb
  have hx1' := s.one_lt_alt
  have hxp : 0 < s.x := by linarith
  have hn1 : 1 ≤ R.n := Formalism.HC.Frame.ord_pos _
  have hnf : (R.n : ℝ) ≤ R.f := by unfold Ranks.f; push_cast; have : (0 : ℝ) ≤ R.n := by positivity
                                   linarith
  obtain ⟨c6, c7, -⟩ := c6 R.n hn1 (hnf.trans hf)
  have hk : (R.k : ℝ) ≤ s.x ^ (5 : ℝ) := le_trans (by exact_mod_cast hkr) hr
  have hb1 : 1 ≤ s.b := Real.one_le_exp (Real.rpow_nonneg hxp.le _)
  have hb2 : 1 ≤ s.b ^ (1 - 1 / 2 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have hb' : 0 ≤ s.b' := by
    unfold Scale.b' Scale.a Scale.b Scale.X'
    positivity
  have o1 : 1 ≤ s.x ^ (5 : ℝ) := Real.one_le_rpow hx1'.le (by norm_num)
  have o2 : 1 ≤ s.x ^ cD := Real.one_le_rpow hx1'.le hcD
  have o3 : 1 ≤ s.x ^ ch := Real.one_le_rpow hx1'.le hch
  have hD : (Delv s cD : ℝ) ≤ 2 * s.x ^ cD := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ s.x ^ cD by positivity)).le
    unfold Delv; linarith
  have hH : (h0v s ch : ℝ) ≤ 4 * s.x ^ ch := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ s.x ^ ch by positivity)).le
    unfold h0v; push_cast; linarith
  have hy : s.x ^ (5 + cD + ch + 2) = s.x ^ (5 : ℝ) * s.x ^ cD * s.x ^ ch * (s.x * s.x) := by
    rw [Real.rpow_add hxp, Real.rpow_add hxp, Real.rpow_add hxp, Real.rpow_two, sq]
  rw [hy] at c4 c6
  obtain ⟨z, hz⟩ : ∃ z, z = s.x ^ (5 : ℝ) * s.x ^ cD * s.x ^ ch := ⟨_, rfl⟩
  rw [← hz] at c4 c6
  have o4 : 1 ≤ s.x ^ (5 : ℝ) * s.x ^ cD := one_le_mul_of_one_le_of_one_le o1 o2
  have z1 : s.x ^ (5 : ℝ) * s.x ^ cD ≤ z := hz ▸ le_mul_of_one_le_right (by linarith) o3
  have z2 : s.x ^ ch ≤ z := hz ▸ le_mul_of_one_le_left (by linarith) o4
  have z3 : s.x ^ (5 : ℝ) ≤ z := (le_mul_of_one_le_right (by linarith) o2).trans z1
  have z4 : (R.k : ℝ) * (Delv s cD : ℝ) ≤ s.x ^ (5 : ℝ) * (2 * s.x ^ cD) :=
    mul_le_mul hk hD (by positivity) (by positivity)
  have z0 : 1 ≤ z := o1.trans z3
  have hxz : 12 ≤ s.x * z := by nlinarith
  have hy12 : 12 * (s.x * z) ≤ z * (s.x * s.x) := by nlinarith
  have hw : z * (s.x * s.x) ≤ s.w'' R.n := (le_mul_of_one_le_left (by positivity) hb2).trans c6
  have h3 : 3 * s.b' ≤ s.b := by nlinarith
  have hzx : z ≤ s.x * z := le_mul_of_one_le_left (by linarith) hx1'.le
  have hmh : (R.m : ℝ) * (h0v s ch : ℝ) ≤ s.x * (4 * z) := mul_le_mul hm (by linarith) (by positivity) hxp.le
  refine ⟨?_, c7, hb', h3, by linarith, by linarith, ?_, hk⟩
  · have : (R.k * (4 * (Delv s cD : ℝ)) + (h0v s ch : ℝ)) ≤ 12 * z := by linarith
    have := mul_le_mul_of_nonneg_left this hxp.le
    linarith
  · unfold Scale.a; nlinarith
end GlobalTheory.EX.WinLow
