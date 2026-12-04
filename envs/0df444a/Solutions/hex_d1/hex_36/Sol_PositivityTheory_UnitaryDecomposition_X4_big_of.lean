-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.X4.big_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:32.991267+00:00
-- url     : https://prove2.me/submissions/7bcd8eb1-bfcc-4181-9588-9c6db4505ebf

import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IntegralGermIndependentOfSystem
import Theorems.hex_47.hex_0e.Thm_PositivityTheory_UnitaryDecomposition_X4_num_C
import Theorems.hex_06.hex_21.Thm_PositivityTheory_UnitaryDecomposition_X4_num_D
import Theorems.hex_45.hex_0a.Thm_PositivityTheory_UnitaryDecomposition_X4_num_Y
import Theorems.hex_6b.hex_8b.Thm_PositivityTheory_UnitaryDecomposition_X4_num_V
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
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
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4
set_option maxHeartbeats 1600000
namespace PositivityTheory.UnitaryDecomposition.X4
theorem _root_.solution (hpw : PwSt) (hg0 : IntegralGermIndependentOfSystem) (hem : EmbSt) : Moment → Analysis → BigProj := by
  rintro hM ⟨hVol, hDec, hInt, -, hDUp, -⟩ n ε lam ε' mu B e H H' _ _ _ _ _ _ π σ ν hν hF hP hπ hσ i hi1 hi2 hi3 v hv hv1
  obtain ⟨hE1, hE2, hE3, hE4⟩ := hem
  obtain ⟨ι, hι, hstab, -⟩ := hE1 ε ε' e hF
  have hn2 := hP.two
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hN3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  obtain ⟨a0, ha0⟩ := hP.neg
  have hB : 2 ≤ B := by
    have h1 := hP.gap (zi e) a0 (by rw [ha0, show ε (zi e) = true from hF.1]; simp)
    have h2 := (abs_sub _ _).trans (add_le_add (hP.bd (zi e)) (hP.bd a0))
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 8 * ((n : ℝ) + 1) * B := ⟨_, rfl⟩
  rw [← hx]
  have hxN : (n : ℝ) + 1 ≤ x := by rw [hx]; nlinarith
  have hx16 : 16 ≤ x := by rw [hx]; nlinarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hR', ⟨dσ, -, hdσ⟩, w, hw, hw1⟩ := hE4 ε' mu σ ν hν hP.hc' hσ
  obtain ⟨-, ⟨dπ, hdπ', hdπ⟩, -⟩ := hE4 ε lam π (muG ε) inferInstance hP.hc hπ
  have hUσ := hE3 ε' σ hσ.2.2.1
  have hUπ := hE3 ε π hπ.2.2.1
  have hres : ∀ h, res ι π h = π (emb e (um h)) := fun h => congrArg π (hι h)
  have hcm : Continuous fun g : UJ ε' => ⟪w, σ (um g) w⟫_ℂ := continuous_const.inner (hUσ.cont w)
  have hdec : ∀ g : UJ ε', ‖⟪w, σ (um g) w⟫_ℂ‖ ≤ x ^ (30 * (n + 1) ^ 2) * hs (um g) ^ (-(6 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    intro g
    have h := hDec n (n + 1) ε' mu H' σ (by omega) (by omega) hP.hc' hσ (by exact_mod_cast hP.gap') w hw hw1 1 n
      (by simp [hs, um, Matrix.one_apply, apply_ite]) g
    have h1 : σ (um (1 : UJ ε')) w = w := DFunLike.congr_fun hUσ.one w
    rw [h1] at h
    refine h.trans (mul_le_mul_of_nonneg_right (num_C (by omega) (by linarith) (by linarith)) ?_)
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) _
  have hm := (hInt n ε' ν hν (by omega) _ _ _ hcm (by push_cast; nlinarith) hdec).1
  have hD : 1 / dσ ≤ x ^ (67 * (n + 1) ^ 2) * ν.real (ball ε' 1) := by
    have h := (hInt n ε' ν hν (by omega) (fun g => ⟪w, σ (um g) w⟫_ℂ * star ⟪w, σ (um g) w⟫_ℂ) ((x ^ (30 * (n + 1) ^ 2)) ^ 2)
      (12 * ((n + 1 : ℕ) : ℝ) ^ 2) (hcm.mul hcm.star) (by push_cast; nlinarith) fun g => by
        have h0 : 0 ≤ hs (um g) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        rw [norm_mul, norm_star, ← sq, show -(12 * ((n + 1 : ℕ) : ℝ) ^ 2) = -(6 * ((n + 1 : ℕ) : ℝ) ^ 2) * (2 : ℕ) by
          push_cast; ring, Real.rpow_mul_natCast h0, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdec g) 2).2
    have h2 := congrArg norm (hdσ.2 w w w w).2
    rw [inner_self_eq_norm_sq_to_K, hw1, norm_div, Complex.norm_real, Real.norm_of_nonneg hdσ.1.le] at h2
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, norm_one] at h2
    rw [← h2]
    exact ((norm_integral_le_integral_norm _).trans h).trans
      (mul_le_mul_of_nonneg_right (num_D hx16 (by linarith)) measureReal_nonneg)
  have hiso : IsIsoMap (onU ε' σ) (res ι π) i := ⟨fun g y => by rw [hres]; exact hi2 g y, hi1⟩
  have hUr : IsU (res ι π) :=
    ⟨by rw [res, map_one]; exact hUπ.one, fun a b => by rw [res, map_mul]; exact hUπ.mul _ _, fun g => hUπ.norm (ι g), fun y => by
      have hc : Continuous fun h : UJ ε' => emb e (um h) := by
        have h1 : Continuous fun h : UJ ε' => um h := Units.continuous_val.comp continuous_subtype_val
        refine continuous_matrix fun a b => ?_
        obtain ⟨a, rfl⟩ := e.surjective a
        obtain ⟨b, rfl⟩ := e.surjective b
        rcases a with a | a <;> rcases b with b | b <;> simp [emb]
        · exact h1.matrix_elem a b
        all_goals exact continuous_const
      simp only [hres]
      exact (hπ.2.2.1.2.2 y).comp_continuous hc fun h => hι h ▸ (ι h).2⟩
  obtain ⟨hc1, hc2⟩ := hpw ν (onU ε' σ) (res ι π) dσ hUσ hUr hdσ w hw1 hm i hiso
    fun j hj => hi3 j fun h y => by rw [← hres]; exact hj h y
  have haa : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint i) = i := ContinuousLinearMap.adjoint_adjoint i
  have hadj : ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ρ : UJ ε' → K →L[ℂ] K}, IsU ρ → ∀ g a b,
      ⟪a, ρ g b⟫_ℂ = ⟪ρ g⁻¹ a, b⟫_ℂ := fun {K} _ _ {ρ} hρ g a b => by
    have ha : a = ρ g (ρ g⁻¹ a) := by
      rw [← ContinuousLinearMap.mul_apply, ← hρ.mul, mul_inv_cancel, hρ.one]; rfl
    conv_lhs => rw [ha]
    exact (LinearIsometry.mk (ρ g : K →ₗ[ℂ] K) (hρ.norm g)).inner_map_map _ b
  have hI : Intertw ε' e π σ (ContinuousLinearMap.adjoint i) := by
    refine ⟨?_, fun h y => ext_inner_left ℂ fun u => ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact i.opNorm_le_bound zero_le_one fun y => by rw [hi1, one_mul]
    · rw [ContinuousLinearMap.adjoint_inner_right, ← hres, hadj hUr, ← hiso.1, ← ContinuousLinearMap.adjoint_inner_right]
      exact (hadj hUσ h u _).symm
  have hmom := hM n ε lam ε' mu B e H H' π σ ν hν hF hP hπ hσ (ContinuousLinearMap.adjoint i) w dσ⁻¹ hI hw1
    (by rw [haa, hi1, hw1]) (inv_pos.2 hdσ.1) hm hc1 (fun a b => by
      rw [haa, ← hc2 a b]; simp only [hres]; rfl) v hv hv1
  rw [haa, ← hx] at hmom
  have hY := num_Y (N := n + 1) (x := x) (by omega) (by linarith) (by push_cast; exact hxN)
  have hone : (1 : ℝ) ≤ x ^ (8 * (n + 1)) := one_le_pow₀ (by linarith)
  obtain ⟨g₀, hg1, hg2⟩ := hg0 ι _ hstab π σ (muG ε) ν dπ dσ hUπ hUσ hdπ hdσ i hiso v w hv1 hw1 (2 * x ^ (8 * (n + 1)))
    (4 * x ^ (24 * (n + 1) ^ 3)) (x ^ (67 * (n + 1) ^ 2)) (by linarith) (by positivity)
    (by simp only [hE2]; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hmom)
    (by
      have hδ : (1 : ℝ) ≤ (100 * ((n + 1 : ℕ) : ℝ) * (B + 1)) ^ 2 := one_le_pow₀ (by push_cast; nlinarith)
      have h1 := hVol (n + 1) ε (muG ε) inferInstance (by omega) ((100 * ((n + 1 : ℕ) : ℝ) * (B + 1)) ^ 2)⁻¹ (x ^ (10 * (n + 1)))
        (inv_pos.2 (by linarith)) ((inv_le_one_of_one_le₀ hδ).trans one_le_two) (by positivity)
      have h2 := hDUp (n + 1) ε lam B H π (muG ε) dπ inferInstance (by omega) hP.hc hπ hP.bd (fun a b hab => le_trans (by
        push_cast
        have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
        linarith) (hP.gap a b hab)) hdπ'
      have h3 := ENNReal.ofReal_le_ofReal (num_V (N := n + 1) (B := B) (x := x) (by omega) hB (by push_cast; exact hx))
      calc _ ≤ ENNReal.ofReal dπ * (ENNReal.ofReal (x ^ (24 * (n + 1) ^ 3)) * muG ε (ball ε _)) := by
            refine mul_le_mul_right ((measure_mono fun g hg => ?_).trans (h1.trans (mul_le_mul_left h3 _))) _
            exact le_trans (le_trans hg hY) (by rw [← pow_mul]; exact le_of_eq (by congr 1; ring))
        _ = ENNReal.ofReal (x ^ (24 * (n + 1) ^ 3)) * (ENNReal.ofReal dπ * muG ε (ball ε _)) := mul_left_comm _ _ _
        _ ≤ ENNReal.ofReal (x ^ (24 * (n + 1) ^ 3)) * 4 := mul_le_mul_right h2 _
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), mul_comm, ENNReal.ofReal_ofNat])
    hD
  refine ⟨g₀, hg1.trans hY, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ‖ContinuousLinearMap.adjoint i (π (umat g₀) v)‖ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ norm_nonneg _
  rw [← hp] at hg2
  refine le_of_le_of_eq ?_ hp
  have h1 : 4 * x ^ (67 * (n + 1) ^ 2) * (4 * x ^ (24 * (n + 1) ^ 3)) ≤ (x ^ (100 * (n + 1) ^ 3)) ^ 2 := by
    calc _ = 16 * x ^ (67 * (n + 1) ^ 2 + 24 * (n + 1) ^ 3) := by rw [pow_add x]; ring
      _ ≤ x * x ^ (67 * (n + 1) ^ 2 + 24 * (n + 1) ^ 3) := by gcongr
      _ ≤ _ := by
        rw [← pow_succ', ← pow_mul]
        refine pow_le_pow_right₀ (by linarith) ?_
        have a1 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have a2 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
  have h2 : 1 ≤ x ^ (100 * (n + 1) ^ 3) * p := by
    refine (one_le_sq_iff₀ (mul_nonneg (pow_pos hx0 _).le hp0)).1 ?_
    rw [mul_pow]
    exact hg2.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  rw [Real.exp_neg, show 100 * ((n : ℝ) + 1) ^ 3 * Real.log x = Real.log (x ^ (100 * (n + 1) ^ 3)) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), inv_le_iff_one_le_mul₀' (by positivity)]
  exact h2
end PositivityTheory.UnitaryDecomposition.X4
