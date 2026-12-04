-- Prove2me | solution 1 for P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_levi_core_c49a085a0b00f257
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:12:45.699206+00:00
-- url     : https://prove2.me/submissions/25cc11b3-df35-4efa-9fb9-a2dbd2d74fbf

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
import Theorems.hex_df.hex_88.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_add_a69ec607f03f1132
import Theorems.hex_d3.hex_ab.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_sub_141707924656ec6a
import Theorems.hex_a2.hex_3a.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_cT_acc8733b3878b576
import Theorems.hex_47.hex_78.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_diagonal_0eb1f7de53c8f983
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet CompanionTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.LeviPt
variable {K : Type} [CommRing K] (c : K →+* K)
namespace GlobalTheory.CompanionTheory.KFin.LeviPt
theorem _root_.solution (hc : ∀ x, c (c x) = x) {n r : ℕ} {Jh : Matrix (Fin n) (Fin n) K}
    {Xa Ya : Matrix (Fin n) (Fin r) K} {Xd Yd : Matrix (Fin r) (Fin n) K}
    (hJ : cT c Jh = Jh) (hXd : Xd = cT c Xa * Jh) (hYd : Yd = cT c Ya * Jh)
    (hxx : Xd * Xa = 0) (hyy : Yd * Ya = 0) (hxy : Xd * Ya = 1)
    (g : GL (Fin n) K) (hg : cT c (g : Matrix (Fin n) (Fin n) K) * Jh * (g : Matrix (Fin n) (Fin n) K) = Jh)
    (B : Matrix (Fin r) (Fin r) K) (hBt : B.BlockTriangular id)
    (hB : (g : Matrix (Fin n) (Fin n) K) * Xa = Xa * B)
    (L : Matrix (Fin n) (Fin n) K)
    (hL : L = Xa * diagonal (fun i => (Yd * (g : Matrix (Fin n) (Fin n) K) * Xa) i i) * Yd
      + Ya * diagonal (fun i => (Xd * (g : Matrix (Fin n) (Fin n) K) * Ya) i i) * Xd
      + (1 - Xa * Yd - Ya * Xd) * (g : Matrix (Fin n) (Fin n) K) * (1 - Xa * Yd - Ya * Xd)) :
    ∃ u : GL (Fin n) K, (u : Matrix (Fin n) (Fin n) K) = L ∧ cT c L * Jh * L = Jh ∧
      (∃ d, L * Xa = Xa * diagonal d) ∧ (∃ d', L * Ya = Ya * diagonal d') ∧
      (∃ B' : Matrix (Fin r) (Fin r) K, B'.BlockTriangular id ∧ (∀ i, B' i i = 1) ∧
        ((u⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) * Xa = Xa * B') ∧
      ∀ z : Fin n → K, Xd *ᵥ z = 0 → ∃ a : Fin r → K,
        (((u⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) - 1) *ᵥ z = Xa *ᵥ a := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) K, M = g := ⟨_, rfl⟩
  obtain ⟨Mi, hMi⟩ : ∃ Mi : Matrix (Fin n) (Fin n) K, Mi = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
    ⟨_, rfl⟩
  have hMMi : M * Mi = 1 := by rw [hM, hMi]; exact Units.mul_inv g
  have hMiM : Mi * M = 1 := by rw [hM, hMi]; exact Units.inv_mul g
  rw [← hM] at hg hB hL
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) K, P = 1 - Xa * Yd - Ya * Xd := ⟨_, rfl⟩
  rw [← hP] at hL
  have hyx : Yd * Xa = 1 := by
    have h := congrArg (cT c) hxy
    rw [Formalism.UG.cT_mul, hXd, Formalism.UG.cT_mul, hJ, cT_cT c hc, Formalism.UG.cT_one] at h
    rw [hYd, Matrix.mul_assoc]; exact h
  have hcXd : cT c Xd = Jh * Xa := by rw [hXd, Formalism.UG.cT_mul, hJ, cT_cT c hc]
  have hcYd : cT c Yd = Jh * Ya := by rw [hYd, Formalism.UG.cT_mul, hJ, cT_cT c hc]
  have exx : ∀ {k : Type} (N : Matrix (Fin r) k K), Xd * (Xa * N) = 0 := fun N => by
    rw [← Matrix.mul_assoc, hxx, Matrix.zero_mul]
  have eyy : ∀ {k : Type} (N : Matrix (Fin r) k K), Yd * (Ya * N) = 0 := fun N => by
    rw [← Matrix.mul_assoc, hyy, Matrix.zero_mul]
  have exy : ∀ {k : Type} (N : Matrix (Fin r) k K), Xd * (Ya * N) = N := fun N => by
    rw [← Matrix.mul_assoc, hxy, Matrix.one_mul]
  have eyx : ∀ {k : Type} (N : Matrix (Fin r) k K), Yd * (Xa * N) = N := fun N => by
    rw [← Matrix.mul_assoc, hyx, Matrix.one_mul]
  have hPXa : P * Xa = 0 := by
    rw [hP]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hyx, hxx, Matrix.mul_one,
      Matrix.mul_zero, sub_self, sub_zero]
  have hPYa : P * Ya = 0 := by
    rw [hP]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hyy, hxy, Matrix.mul_one,
      Matrix.mul_zero, sub_self, sub_zero]
  have hXdP : Xd * P = 0 := by
    rw [hP]; simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hxx, hxy, Matrix.zero_mul,
      Matrix.one_mul, sub_self, sub_zero]
  have hYdP : Yd * P = 0 := by
    rw [hP]; simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hyy, hyx, Matrix.zero_mul,
      Matrix.one_mul, sub_self, sub_zero]
  have hPP : P * P = P := by
    have h : P * P = P * (1 - Xa * Yd - Ya * Xd) := by rw [← hP]
    rw [h, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPXa, ← Matrix.mul_assoc, hPYa,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero, sub_zero]
  have ePP : ∀ {k : Type} (N : Matrix (Fin n) k K), P * (P * N) = P * N := fun N => by
    rw [← Matrix.mul_assoc, hPP]
  have ePx : ∀ {k : Type} (N : Matrix (Fin r) k K), P * (Xa * N) = 0 := fun N => by
    rw [← Matrix.mul_assoc, hPXa, Matrix.zero_mul]
  have ePy : ∀ {k : Type} (N : Matrix (Fin r) k K), P * (Ya * N) = 0 := fun N => by
    rw [← Matrix.mul_assoc, hPYa, Matrix.zero_mul]
  have exP : ∀ {k : Type} (N : Matrix (Fin n) k K), Xd * (P * N) = 0 := fun N => by
    rw [← Matrix.mul_assoc, hXdP, Matrix.zero_mul]
  have eyP : ∀ {k : Type} (N : Matrix (Fin n) k K), Yd * (P * N) = 0 := fun N => by
    rw [← Matrix.mul_assoc, hYdP, Matrix.zero_mul]
  have hMJ : cT c M * Jh = Jh * Mi := by
    calc cT c M * Jh = cT c M * Jh * (M * Mi) := by rw [hMMi, Matrix.mul_one]
      _ = (cT c M * Jh * M) * Mi := by simp only [Matrix.mul_assoc]
      _ = Jh * Mi := by rw [hg]
  have hBX : cT c B * Xd = Xd * Mi := by
    rw [hXd, ← Matrix.mul_assoc, ← Formalism.UG.cT_mul, ← hB, Formalism.UG.cT_mul]
    simp only [Matrix.mul_assoc, hMJ]
  have hBC : cT c B * (Xd * M * Ya) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBX, Matrix.mul_assoc Xd Mi M, hMiM, Matrix.mul_one, hxy]
  have hCB : (Xd * M * Ya) * cT c B = 1 := mul_eq_one_comm.mp hBC
  have hBiB : cT c (Xd * M * Ya) * B = 1 := by
    have h := congrArg (cT c) hBC
    rwa [Formalism.UG.cT_mul, cT_cT c hc, Formalism.UG.cT_one] at h
  have hBBi : B * cT c (Xd * M * Ya) = 1 := mul_eq_one_comm.mp hBiB
  have hBit : (cT c (Xd * M * Ya)).BlockTriangular id := by
    haveI : Invertible B := invertibleOfRightInverse B _ hBBi
    have h := Matrix.blockTriangular_inv_of_blockTriangular hBt
    rwa [Matrix.inv_eq_right_inv hBBi] at h
  have hdiag : ∀ i, c ((Xd * M * Ya) i i) * B i i = 1 := by
    intro i
    have h := congrFun (congrFun hBiB i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h
    · rw [Matrix.one_apply_eq] at h; exact h
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h' | h'
      · rw [hBit h', zero_mul]
      · rw [hBt h', mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'

  have hYMX : Yd * M * Xa = B := by rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hyx, Matrix.one_mul]
  rw [hYMX] at hL
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin r) (Fin r) K, D = diagonal (fun i => B i i) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : Matrix (Fin r) (Fin r) K, D' = diagonal (fun i => (Xd * M * Ya) i i) := ⟨_, rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ Ds : Matrix (Fin r) (Fin r) K, Ds = diagonal (fun i => c (B i i)) := ⟨_, rfl⟩
  obtain ⟨D's, hD's⟩ : ∃ D's : Matrix (Fin r) (Fin r) K, D's = diagonal (fun i => c ((Xd * M * Ya) i i)) :=
    ⟨_, rfl⟩
  rw [← hD, ← hD'] at hL
  have hcD : cT c D = Ds := by rw [hD, hDs, cT_diagonal]
  have hcD' : cT c D' = D's := by rw [hD', hD's, cT_diagonal]
  have eDsD' : ∀ {k : Type} (N : Matrix (Fin r) k K), Ds * (D' * N) = N := fun N => by
    rw [← Matrix.mul_assoc, hDs, hD', diagonal_mul_diagonal]
    convert Matrix.one_mul N
    rw [← diagonal_one]; congr 1; funext i
    have h := congrArg c (hdiag i)
    rw [map_mul, hc, map_one, mul_comm] at h
    exact h
  have eD'sD : ∀ {k : Type} (N : Matrix (Fin r) k K), D's * (D * N) = N := fun N => by
    rw [← Matrix.mul_assoc, hD's, hD, diagonal_mul_diagonal]
    convert Matrix.one_mul N
    rw [← diagonal_one]; congr 1; funext i
    exact hdiag i
  have hXdMP : Xd * (M * P) = 0 := by
    have h1 : cT c B * (Xd * (M * P)) = 0 := by
      rw [← Matrix.mul_assoc, hBX, Matrix.mul_assoc, ← Matrix.mul_assoc Mi, hMiM, Matrix.one_mul, hXdP]
    calc Xd * (M * P) = (Xd * M * Ya * cT c B) * (Xd * (M * P)) := by rw [hCB, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc _ (cT c B), h1, Matrix.mul_zero]
  have hMiXa : Mi * Xa = Xa * cT c (Xd * M * Ya) := by
    calc Mi * Xa = Mi * Xa * (B * cT c (Xd * M * Ya)) := by rw [hBBi, Matrix.mul_one]
      _ = Mi * (M * Xa) * cT c (Xd * M * Ya) := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = Xa * cT c (Xd * M * Ya) := by rw [← Matrix.mul_assoc Mi, hMiM, Matrix.one_mul]
  have h1 : P * (M * P) = M * P - Xa * (Yd * (M * P)) := by
    rw [show P * (M * P) = (1 - Xa * Yd - Ya * Xd) * (M * P) by rw [← hP], Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc Xa, Matrix.mul_assoc Ya, hXdMP, Matrix.mul_zero, sub_zero]
  have hPMiPMP : P * (Mi * (P * (M * P))) = P := by
    rw [h1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc Mi M, hMiM, Matrix.one_mul, hPP,
      ← Matrix.mul_assoc Mi Xa, hMiXa, Matrix.mul_assoc Xa, ePx, sub_zero]
  obtain ⟨m', hm'⟩ : ∃ m' : Matrix (Fin n) (Fin n) K, m' = Ya * (Ds * Xd) + Xa * (D's * Yd) + P * (Mi * P) :=
    ⟨_, rfl⟩
  have hm'L : m' * L = 1 := by
    clear * - hm' hL exx eyy exy eyx exP eyP ePx ePy ePP eDsD' eD'sD hPMiPMP hP
    rw [hm', hL]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, exx, eyy, exy, eyx, exP, eyP, ePx, ePy,
      ePP, eDsD', eD'sD, hPMiPMP, Matrix.mul_zero, add_zero, zero_add]
    rw [hP]; abel
  have hLm' : L * m' = 1 := mul_eq_one_comm.mp hm'L
  have hPJ : cT c P * Jh = Jh * P := by
    rw [hP, cT_sub, cT_sub, Formalism.UG.cT_one, Formalism.UG.cT_mul, Formalism.UG.cT_mul, hcYd, hcXd]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hXd.symm,
      hYd.symm]
    abel
  have ePJ : ∀ (N : Matrix (Fin n) (Fin n) K), cT c P * (Jh * N) = Jh * (P * N) := fun N => by
    rw [← Matrix.mul_assoc, hPJ, Matrix.mul_assoc]
  have eMJ : ∀ (N : Matrix (Fin n) (Fin n) K), cT c M * (Jh * N) = Jh * (Mi * N) := fun N => by
    rw [← Matrix.mul_assoc, hMJ, Matrix.mul_assoc]
  have hcL : cT c L * Jh = Jh * m' := by
    rw [hL, hm']
    simp only [cT_add, Formalism.UG.cT_mul, hcXd, hcYd, hcD, hcD', Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      hXd.symm, hYd.symm, hPJ, eMJ, ePJ]
  have hunit : cT c L * Jh * L = Jh := by
    rw [hcL, Matrix.mul_assoc, hm'L, Matrix.mul_one]
  have hLXa : L * Xa = Xa * D := by
    rw [hL]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hyx, hxx, hPXa, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hLYa : L * Ya = Ya * D' := by
    rw [hL]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hyy, hxy, hPYa, Matrix.mul_one, Matrix.mul_zero, add_zero,
      zero_add]
  have em'Xa : ∀ {k : Type} (N : Matrix (Fin r) k K), m' * (Xa * N) = Xa * (D's * N) := fun N => by
    rw [hm']
    simp only [Matrix.add_mul, Matrix.mul_assoc, exx, eyx, ePx, Matrix.mul_zero, add_zero, zero_add]
  have hLP : L * P = P * (M * P) := by
    rw [hL]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hYdP, hXdP, hPP, Matrix.mul_zero, zero_add]
  refine ⟨⟨L, m', hLm', hm'L⟩, rfl, hunit, ⟨_, hD ▸ hLXa⟩, ⟨_, hD' ▸ hLYa⟩, ?_, ?_⟩
  · refine ⟨D's * B, ?_, ?_, ?_⟩
    · intro i j h
      rw [hD's, diagonal_mul, hBt h, mul_zero]
    · intro i
      rw [hD's, diagonal_mul]
      exact hdiag i
    · change m' * (g : Matrix (Fin n) (Fin n) K) * Xa = Xa * (D's * B)
      rw [← hM, Matrix.mul_assoc, hB, em'Xa]
  · intro z hz
    refine ⟨(D's * B * Yd + D's * (Yd * (M * P)) - Yd) *ᵥ z, ?_⟩
    change (m' * (g : Matrix (Fin n) (Fin n) K) - 1) *ᵥ z = _
    rw [← hM]
    have hz' : z = (Xa * Yd + P) *ᵥ z := by
      rw [show Xa * Yd + P = 1 - Ya * Xd by rw [hP]; abel, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, sub_zero]
    have h2 : m' * (M * P) = Xa * (D's * (Yd * (M * P))) + P := by
      conv_lhs => rw [show M * P = Xa * (Yd * (M * P)) + P * (M * P) by rw [h1]; abel]
      rw [Matrix.mul_add, em'Xa, ← hLP, ← Matrix.mul_assoc m' L P, hm'L, Matrix.one_mul]
    have key : (m' * M - 1) * (Xa * Yd + P) = Xa * (D's * B * Yd + D's * (Yd * (M * P)) - Yd) := by
      calc (m' * M - 1) * (Xa * Yd + P) = m' * (M * Xa) * Yd + m' * (M * P) - Xa * Yd - P := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]; abel
        _ = Xa * (D's * B) * Yd + (Xa * (D's * (Yd * (M * P))) + P) - Xa * Yd - P := by rw [hB, em'Xa, h2]
        _ = Xa * (D's * B * Yd + D's * (Yd * (M * P)) - Yd) := by
            simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]; abel
    conv_lhs => rw [hz']
    rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec]
end GlobalTheory.CompanionTheory.KFin.LeviPt
