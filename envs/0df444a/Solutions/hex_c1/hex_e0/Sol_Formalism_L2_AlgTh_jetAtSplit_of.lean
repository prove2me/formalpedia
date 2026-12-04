-- Prove2me | solution 1 for Formalism.L2.AlgTh.jetAtSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:20.53686+00:00
-- url     : https://prove2.me/submissions/76025a8c-3546-498f-a707-a5113ce4cbc2

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_7d.hex_38.Thm_Formalism_L2_AlgTh_KerB_desc_cases
import Theorems.hex_78.hex_0d.Thm_Formalism_L2_AlgTh_KerB_opU_flat
import Theorems.hex_c8.hex_95.Thm_Formalism_L2_AlgTh_KerB_alV_flat
import Theorems.hex_db.hex_40.Thm_Formalism_L2_AlgTh_KerB_herm_hSc
import Theorems.hex_7f.hex_f3.Thm_Formalism_L2_AlgTh_KerB_posDef_hSc
import Theorems.hex_c0.hex_79.Thm_Formalism_L2_AlgTh_KerB_cLat_comap
import Theorems.hex_b1.hex_3f.Thm_Formalism_L2_AlgTh_KerB_isReps_comap
import Theorems.hex_b2.hex_c1.Thm_Formalism_L2_AlgTh_KerB_alphaQ_natSmul
import Theorems.hex_9c.hex_78.Thm_Formalism_L2_AlgTh_KerB_prod_const_pow
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_16.hex_23.Thm_Formalism_L2_AlgTh_KerA_mem_killIn
import Theorems.hex_34.hex_d2.Thm_Formalism_L2_AlgTh_LocalJetRescaling_norm_natCast
import Theorems.hex_0e.hex_df.Thm_Formalism_L2_AlgTh_SC_mem_cLat
import Theorems.hex_c5.hex_d9.Thm_Formalism_L2_AlgTh_SC_relIdx_cLat
import Theorems.hex_43.hex_73.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_odd_b
import Theorems.hex_53.hex_99.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_qint_smul_mem
import Theorems.hex_3f.hex_42.Thm_Formalism_L2_AlgTh_XiConnection_norm_phase
import Theorems.hex_4d.hex_ea.Thm_Formalism_L2_AlgTh_XiConnection_norm_root
import Theorems.hex_3d.hex_4d.Thm_Formalism_L2_AlgTh_XiTorsion_altE_int
import Theorems.hex_90.hex_04.Thm_Formalism_L2_AlgTh_XiTorsion_altE_smul_left
import Theorems.hex_73.hex_48.Thm_Formalism_L2_AlgTh_XiTorsion_altE_smul_right
import Theorems.hex_80.hex_4c.Thm_Formalism_L2_AlgTh_XiTorsion_mem_cLat
import Theorems.hex_17.hex_93.Thm_Formalism_L2_AlgTh_XiTorsion_norm_root
import Theorems.hex_fc.hex_37.Thm_Formalism_L2_AlgTh_XiTorsion_opU_cmul
import Theorems.hex_0a.hex_a2.Thm_Formalism_L2_AlgTh_XiTorsion_qint_conj
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a1.hex_32.Thm_Formalism_L2_Ker_heisHyp_of
import Theorems.hex_31.hex_2a.Thm_Formalism_L2_Ker_herm_HV
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_82.hex_f3.Thm_Formalism_L2_Th1_B_Fib_sum_reps
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_3a.hex_93.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_id
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_3d.hex_e5.Thm_Formalism_L2_Th1_E_TransW_norm_root
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_4b.hex_2c.Thm_Formalism_L2_Th1_F_opUMul
import Theorems.hex_de.hex_bd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_odd_b
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_e8.hex_6e.Thm_Formalism_L2_Th1_H_Inv_sum_reps
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_14.hex_ee.Thm_Formalism_L2_Th1_H_TripleData_swap
import Theorems.hex_62.hex_e6.Thm_Formalism_L2_Th1_H_opUAnalytic
import Theorems.hex_a5.hex_a8.Thm_Formalism_L2_Th1_H_opUMul
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
import Theorems.hex_74.hex_b9.Thm_Formalism_L2_Th1_Top_HAux_odd_b
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_a6.hex_d6.Thm_Formalism_LT_LTL_prod_const_pow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_e2.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_prod
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_fa.hex_72.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_prod
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_0c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_prod
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_42.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_prod
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_SES_swap
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
open Formalism.L2.Th1.H (matH altE IsReps opU sumU alphaQ taylorMv relIdx)
open Formalism.L2.Ker (VCx DVar LamC BC AC HV alV embH volC repsOf desc derivAt0 jetC)
open Formalism.L2.Th1.GD (frameM)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)
namespace Formalism.L2.AlgTh
theorem _root_.solution (hC : SelfDualLatticeThetaPadicIntegrality) (f1 : KerIndForm) (f2 : RepsSplit) (f3 : HalfKill) (f4 : LiftKill) (f5 : HalfP)
    (f6 : CardSAB) (f7 : IdxPi) (f8 : TaylorJet) (f9 : LinSubDiag) : JetAtSplit := by
  intro X A a b S N N' a₀ b₀ c₀ ha hd lam hlam p _ ι hp2 hpd hK hN hN' hLa π pE hπ hππ hS c' x hc' hpc' hx m
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hOK, hsc, hLat, hSD, hSt, hθ, hInt, hLoc, ⟨J, hJ, v, M, hv, hM, hfr⟩, hchi⟩ := hK

  suffices hmain : ‖ι (jetC A.cD (A.thInd S N N' (p * c') x) m)‖ * ‖ι (conj π)‖ ^ m.degree *
      ‖(p : ℂ_[p])‖ ^ (Fintype.card X.Tau * b * a) ≤ 1 by
    have hjk : A.jetK S N N' (p * c') x m =
        desc A.σ₀ ((A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd S N N' (p * c') x) m) := rfl
    rw [hjk]
    rcases KerB.desc_cases A.σ₀ ((A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd S N N' (p * c') x) m) with h | h
    · rw [h, map_mul, norm_mul, map_inv₀, norm_inv, hchi, inv_one, one_mul]; exact hmain
    · rw [h, map_zero, norm_zero, zero_mul, zero_mul]; exact zero_le_one
  by_cases hvol : 0 < volC A.AA S N N'
  swap
  · have h0 : A.thInd S N N' (p * c') x = fun _ => 0 := by
      funext z
      have : Real.sqrt (volC A.AA S N N') = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 hvol)
      show ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ)⁻¹ * _ = 0
      rw [this]; simp
    have hj0 : jetC A.cD (A.thInd S N N' (p * c') x) m = 0 := by
      rw [h0]; unfold jetC derivAt0; simp
    rw [hj0]; simp

  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hπ0 : π ≠ 0 := by rintro rfl; rw [zero_mul] at hππ; exact hp0 hππ.symm
  have hπ'0 : conj π ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hcq : IsQInt A.d (conj π) := XiTorsion.qint_conj A.d π hπ
  have hΛq : ∀ β : ℂ, IsQInt A.d β → ∀ y ∈ lamF A N N', β • y ∈ lamF A N N' :=
    TensorIntegralTorsion.qint_smul_mem (lamF A N N') b₀ A.d (TensorIntegralTorsion.odd_b hOK) hSt
  obtain ⟨-, -, -, -, -, hall⟩ := id hLa
  obtain ⟨hfix, hSDV, hSCV⟩ := hall N N' hN hN'
  obtain ⟨-, -, -, -, hallH⟩ := Formalism.L2.Ker.heisHyp_of A a b S hLa
  obtain ⟨-, hcc⟩ := hallH N N' hN hN'
  have hcpos : 0 < p * c' := Nat.mul_pos hp.pos hc'
  obtain ⟨-, hi1, hi2, -⟩ := hcc (p * c') hcpos
  set Λ := LamC (X.embC A.σ₀) A.δ A.AA N N' with hΛdef
  set B := BC (X.embC A.σ₀) A.δ A.AA S N N' (p * c') with hBdef
  have hrel1 : relIdx Λ (killIn (c' : ℂ) B Λ) ≠ 0 := fun h0 =>
    hi2 (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_left h0)
  have hrel2 : relIdx Λ (killIn (p : ℂ) B Λ) ≠ 0 := fun h0 =>
    hi2 (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_left h0)
  set S₁ := repsOf Λ (killIn (c' : ℂ) B Λ) with hS₁def
  set S₂ := repsOf Λ (killIn (p : ℂ) B Λ) with hS₂def
  have hS₁ : IsReps Λ (killIn (c' : ℂ) B Λ) S₁ := Formalism.L2.Ker.repsOf_spec _ _ hrel1
  have hS₂ : IsReps Λ (killIn (p : ℂ) B Λ) S₂ := Formalism.L2.Ker.repsOf_spec _ _ hrel2
  have hcop : Nat.Coprime c' p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc')
  have hkill : ∀ y ∈ B, (((c' * p : ℕ) : ℂ)) • y ∈ Λ := by
    intro y hy; rw [mul_comm c' p]; exact f3 X A a b S N N' (p * c') hN hN' hLa hcpos y hy
  have hF1 := f1 X A a b S N N' (p * c') x hN hN' hLa hcpos hvol c' p hcop hkill S₁ S₂ hS₁ hS₂

  set SA := repsOf B (Λ ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' (p * c')) with hSAdef
  have hSAB := f6 X A a b S N N' (p * c') hN hN' hLa hcpos
  have hSBspec : IsReps Λ B (repsOf Λ B) := Formalism.L2.Ker.repsOf_spec Λ B hi2
  obtain ⟨hsplitc, hprime⟩ := f2 (VCx X.Tau a b) B Λ c' p hcop hkill _ S₁ S₂ hSBspec hS₁ hS₂
  have hS1p : ¬ p ∣ S₁.card := fun h => hpc' (hprime p hp h)
  have hS₂P := f5 X A a b S N N' p hp hp2 hpd hN hN' hLa π pE hπ hππ hS c' hc' hpc' S₂ hS₂
  set Sa := S₂.image (flat X.Tau a b).symm with hSadef
  have hSa : IsReps (cLat (conj π) (lamF A N N')) (cLat (conj π / π) (lamF A N N')) Sa := by
    have h := KerB.isReps_comap (flat X.Tau a b) _ _ _ hS₂P
    rw [← KerB.cLat_comap, ← KerB.cLat_comap] at h
    exact h
  have hcardSa := f7 (DVar X.Tau a b) (lamF A N N') hLat p hp π hππ (hΛq π hπ) (hΛq _ hcq) Sa hSa
  have hcardS2 : S₂.card = p ^ Fintype.card (DVar X.Tau a b) := by
    rw [← hcardSa, hSadef, Finset.card_image_of_injective _ (flat X.Tau a b).symm.injective]
  have hSAcard : (SA.card : ℂ) = (S₁.card : ℂ) * (p : ℂ) ^ Fintype.card (DVar X.Tau a b) := by
    rw [hSAB, hsplitc, hcardS2]; push_cast; ring

  have hrelSb : relIdx (cLat (conj π) (lamF A N N')) (lamF A N N') ≠ 0 := by
    have h1 := SC.relIdx_cLat (lamF A N N') hLat (conj π) hπ'0 (hΛq _ hcq)
    intro h0
    rw [h0, Nat.cast_zero] at h1
    have : Complex.normSq (conj π) ≠ 0 := by rw [Complex.normSq_conj]; exact (Complex.normSq_pos.2 hπ0).ne'
    exact (pow_ne_zero _ this) h1.symm
  set Sb := repsOf (cLat (conj π) (lamF A N N')) (lamF A N N') with hSbdef
  have hSb : IsReps (cLat (conj π) (lamF A N N')) (lamF A N N') Sb := Formalism.L2.Ker.repsOf_spec _ _ hrelSb

  set Ψ : (DVar X.Tau a b → ℂ) → ℂ := fun y => if y ∈ cLat (conj π) (lamF A N N') then ((S₁.card : ℂ))⁻¹ else 0 with hΨdef
  have hΨ : ∀ y ∈ Sb, ‖ι (Ψ y)‖ ≤ 1 := by
    intro y _
    simp only [hΨdef]
    split_ifs
    · rw [map_inv₀, map_natCast, norm_inv, LocalJetRescaling.norm_natCast p hS1p, inv_one]
    · simp
  set s := embH (X.embC A.σ₀) A.δ (A.liftW S N N' (p * c') x) with hsdef
  have hsΛ : (c' : ℂ) • s ∈ Λ := f4 X A a b S N N' (p * c') c' x hN hN' hLa hcpos hc' (Dvd.intro_left p rfl) hx
  set r : ↥S₁ → ℂ := fun k => alV A.d A.sc s * alV A.d A.sc k.1 *
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (HV A.sc) (-s) k.1 : ℂ)) with hrdef
  set t : ↥S₁ → DVar X.Tau a b → ℂ := fun k => (flat X.Tau a b).symm (-s + k.1) with htdef
  have hyΛ : ∀ k : ↥S₁, (c' : ℂ) • k.1 ∈ Λ := fun k => (KerA.mem_killIn.1 (hS₁.1 k.1 k.2)).2
  have hα1 : ∀ y : VCx X.Tau a b, (c' : ℂ) • y ∈ Λ → ‖ι (alV A.d A.sc y)‖ = 1 := by
    intro y hy
    apply XiTorsion.norm_root ι _ (2 * c' ^ 2) (by positivity)
    have h1 := hSCV.1 _ hy
    have h2 : alV A.d A.sc ((c' : ℂ) • y) = alV A.d A.sc y ^ (c' ^ 2) := KerB.alphaQ_natSmul _ _ y c'
    rw [pow_mul', ← h2]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hr : ∀ k, ‖ι (r k)‖ ≤ 1 := by
    intro k
    simp only [hrdef, map_mul, norm_mul, hα1 s hsΛ, hα1 k.1 (hyΛ k), one_mul]
    have hs' : (c' : ℂ) • (-s) ∈ Λ := by rw [smul_neg]; exact Λ.neg_mem hsΛ
    obtain ⟨q, hq⟩ := XiTorsion.altE_int hSDV hs' (hyΛ k)
    rw [XiTorsion.altE_smul_left, XiTorsion.altE_smul_right] at hq
    rw [XiConnection.norm_phase ι _ (c' * c') (Nat.mul_pos hc' hc') q (by push_cast; linarith)]
  have ht : ∀ k, (c' : ℂ) • t k ∈ lamF A N N' := by
    intro k
    show flat X.Tau a b ((c' : ℂ) • (flat X.Tau a b).symm (-s + k.1)) ∈ Λ
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_add, smul_neg]
    exact Λ.add_mem (Λ.neg_mem hsΛ) (hyΛ k)
  set Afr : J → DVar X.Tau a b → ℂ_[p] := fun j k => ι (conj π) * M j k with hAfrdef
  have hAfr : ∀ j k, ‖Afr j k‖ ≤ ‖ι (conj π)‖ := by
    intro j k
    simp only [hAfrdef, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hM j k)
  have hJI := hC a₀ b₀ c₀ A.d ha hd lam hlam hOK (DVar X.Tau a b) (hSc X.Tau a b A.sc) (lamF A N N')
    (KerB.herm_hSc A.sc) (KerB.posDef_hSc A.sc hsc) hLat hSD hSt (thF A N N') hθ p hp2 hpd ι hInt hLoc π hπ hππ
    Sa Sb hSa hSb Ψ hΨ (↥S₁) r t c' hr hc' hpc' ht J v hv (DVar X.Tau a b) Afr hAfr

  have hxh : ∀ a' ∈ Sa, xiHat (matH (hSc X.Tau a b A.sc)) (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sb a' = ((SA.card : ℂ))⁻¹ := by
    intro a' ha'
    obtain ⟨μ, hμ, hμa⟩ := XiTorsion.mem_cLat (hSa.1 a' ha')
    unfold xiHat
    obtain ⟨b0, _, hb0, hsum⟩ := Formalism.L2.Th1.H.Inv.sum_reps hSb
      (fun y => Ψ y * Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE (matH (hSc X.Tau a b A.sc)) y a' : ℂ)))
      (fun y _ hy => by simp [hΨdef, hy])
    rw [hsum]
    obtain ⟨l, hl, hlb⟩ := XiTorsion.mem_cLat hb0
    have hint : ∃ q : ℤ, altE (matH (hSc X.Tau a b A.sc)) b0 a' = q := by
      have e : altE (matH (hSc X.Tau a b A.sc)) b0 a' = altE (matH (hSc X.Tau a b A.sc)) (π • l) μ := by
        rw [hlb, hμa]
        unfold altE
        congr 1
        rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, LinearMap.map_smul, LinearMap.smul_apply]
        simp only [smul_eq_mul, map_div₀, Complex.conj_conj]
        field_simp
      rw [e]; exact XiTorsion.altE_int hSD (hΛq π hπ l hl) hμ
    obtain ⟨q, hq⟩ := hint
    simp only [hΨdef, if_pos hb0, hq]
    have hex : Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * ((q : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨-q, by push_cast; ring⟩
    rw [hex, mul_one, hSAcard]
    push_cast
    rw [mul_inv, mul_comm]
  have hxiG : ∀ v, xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc))) (thF A N N')
      (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb v =
      ((SA.card : ℂ))⁻¹ * sumU (HV A.sc) (alV A.d A.sc) S₂ (A.e a b N N') (flat X.Tau a b v) := by
    intro v
    unfold xiG
    have e1 : ∀ a' ∈ Sa, xiHat (matH (hSc X.Tau a b A.sc)) (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sb a' *
        alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc)) a' * opU (matH (hSc X.Tau a b A.sc)) a' (thF A N N') v =
        ((SA.card : ℂ))⁻¹ * (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc)) a' *
          opU (matH (hSc X.Tau a b A.sc)) a' (thF A N N') v) := fun a' ha' => by rw [hxh a' ha']; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    congr 1
    rw [hSadef, Finset.sum_image (fun y _ y' _ h => (flat X.Tau a b).symm.injective h)]
    show _ = ∑ y ∈ S₂, alV A.d A.sc y * opU (HV A.sc) y (A.e a b N N') (flat X.Tau a b v)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [KerB.opU_flat, ← KerB.alV_flat, LinearEquiv.apply_symm_apply]
    rfl

  have hfun : (fun z => ∑ k : ↥S₁, r k * opU (matH (hSc X.Tau a b A.sc)) (t k)
      (xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc))) (thF A N N')
        (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb) z) = fun z => A.thInd S N N' (p * c') x (flat X.Tau a b z) := by
    funext z
    rw [hF1 (flat X.Tau a b z)]
    have hx' : xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc))) (thF A N N')
        (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb =
        fun v => ((SA.card : ℂ))⁻¹ * sumU (HV A.sc) (alV A.d A.sc) S₂ (A.e a b N N') (flat X.Tau a b v) := funext hxiG
    rw [hx', ← Finset.sum_coe_sort S₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hrdef, htdef]
    rw [XiTorsion.opU_cmul, ← KerB.opU_flat,
      Formalism.L2.Th1.H.opUMul _ (HV A.sc) (Formalism.L2.Ker.herm_HV A.sc) (-s) k.1]
    ring

  have hxiAn : AnalyticOnNhd ℂ (xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc)))
      (thF A N N') (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb) Set.univ := by
    have e : xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc)))
        (thF A N N') (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb = fun v => ∑ a' ∈ Sa,
          (xiHat (matH (hSc X.Tau a b A.sc)) (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sb a' *
            alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc)) a') * opU (matH (hSc X.Tau a b A.sc)) a' (thF A N N') v := by
      funext v; rfl
    rw [e]
    have h := Finset.analyticOnNhd_sum (𝕜 := ℂ) (s := Set.univ) (f := fun a' v =>
      (xiHat (matH (hSc X.Tau a b A.sc)) (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sb a' *
        alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc)) a') * opU (matH (hSc X.Tau a b A.sc)) a' (thF A N N') v) Sa
      (fun a' _ => analyticOnNhd_const.mul (Formalism.L2.Th1.H.opUAnalytic _ (matH (hSc X.Tau a b A.sc)) a' _ hθ.1))
    convert h using 1
    funext v
    simp [Finset.sum_apply]
  have hΦ : AnalyticOnNhd ℂ (fun z => ∑ k : ↥S₁, r k * opU (matH (hSc X.Tau a b A.sc)) (t k)
      (xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc))) (thF A N N')
        (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb) z) Set.univ :=
    by
      have h := Finset.analyticOnNhd_sum (𝕜 := ℂ) (s := Set.univ) (f := fun k z => r k * opU (matH (hSc X.Tau a b A.sc)) (t k)
        (xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc))) (thF A N N')
          (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb) z) Finset.univ
        (fun k _ => analyticOnNhd_const.mul (Formalism.L2.Th1.H.opUAnalytic _ (matH (hSc X.Tau a b A.sc)) (t k) _ hxiAn))
      convert h using 1
      funext z
      simp [Finset.sum_apply]
  have hAn : AnalyticOnNhd ℂ (A.thInd S N N' (p * c') x) Set.univ := by
    have e : A.thInd S N N' (p * c') x = fun u => (fun z => ∑ k : ↥S₁, r k * opU (matH (hSc X.Tau a b A.sc)) (t k)
        (xiG (matH (hSc X.Tau a b A.sc)) (alphaQ (Real.sqrt A.d / 2) (matH (hSc X.Tau a b A.sc))) (thF A N N')
          (p ^ Fintype.card (DVar X.Tau a b)) Ψ Sa Sb) z) ((flat X.Tau a b).symm u) := by
      funext u
      rw [hfun]
      simp only [LinearEquiv.apply_symm_apply]
    rw [e]
    intro u _
    have hlin : AnalyticAt ℂ (fun u => (flat X.Tau a b).symm u) u :=
      (LinearMap.toContinuousLinearMap ((flat X.Tau a b).symm : VCx X.Tau a b →ₗ[ℂ] (DVar X.Tau a b → ℂ))).analyticAt u
    exact (hΦ _ (Set.mem_univ _)).comp hlin

  have hT := f8 X.Tau a b (A.thInd S N N' (p * c') x) hAn m
  have hco := hJI m
  unfold serLin at hco
  rw [hfun] at hco
  have hfrd : frameM (ι : ℂ →+* ℂ_[p]) v Afr = fun i k => if i = k then ι (conj π) * ι (A.cD k.1) else 0 := by
    funext i k
    have e : frameM (ι : ℂ →+* ℂ_[p]) v Afr i k = ι (conj π) * frameM (ι : ℂ →+* ℂ_[p]) v M i k := by
      unfold frameM
      simp only [hAfrdef]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : frameM (ι : ℂ →+* ℂ_[p]) v M i k = if i = k then ι (A.cD k.1) else 0 := hfr i k
    rw [e, h2]
    split_ifs <;> first | rfl | simp
  rw [hfrd, MvPowerSeries.coeff_C_mul] at hco
  have e9 := f9 ℂ_[p] (DVar X.Tau a b) (fun k => ι (conj π) * ι (A.cD k.1))
    (MvPowerSeries.map (ι : ℂ →+* ℂ_[p]) (taylorMv fun z => A.thInd S N N' (p * c') x (flat X.Tau a b z))) m
  rw [e9, MvPowerSeries.coeff_map] at hco
  have hjet : ι (jetC A.cD (A.thInd S N N' (p * c') x) m) =
      (m.prod fun k e => ι (A.cD k.1) ^ e) * ((mfact m : ℂ_[p]) *
        (ι : ℂ →+* ℂ_[p]) (MvPowerSeries.coeff m (taylorMv fun z => A.thInd S N N' (p * c') x (flat X.Tau a b z)))) := by
    unfold jetC
    rw [← hT, map_mul, map_mul, map_natCast, map_finsuppProd]
    simp only [map_pow]
    rfl
  have hprod : (m.prod fun k e => (ι (conj π) * ι (A.cD k.1)) ^ e) =
      ι (conj π) ^ m.degree * (m.prod fun k e => ι (A.cD k.1) ^ e) := by
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul, KerB.prod_const_pow]
  have hcard : Fintype.card (DVar X.Tau a b) = Fintype.card X.Tau * b * a := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hfin : (mfact m : ℂ_[p]) * ((p : ℂ_[p]) ^ Fintype.card (DVar X.Tau a b) *
      ((m.prod fun k e => (ι (conj π) * ι (A.cD k.1)) ^ e) *
        (ι : ℂ →+* ℂ_[p]) (MvPowerSeries.coeff m (taylorMv fun z => A.thInd S N N' (p * c') x (flat X.Tau a b z))))) =
      ι (jetC A.cD (A.thInd S N N' (p * c') x) m) * ι (conj π) ^ m.degree * (p : ℂ_[p]) ^ (Fintype.card X.Tau * b * a) := by
    rw [hjet, hprod, hcard]; ring
  rw [hfin, norm_mul, norm_mul, norm_pow, norm_pow] at hco
  exact hco
end Formalism.L2.AlgTh
