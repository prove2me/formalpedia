-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.sMemLeft_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:37.696883+00:00
-- url     : https://prove2.me/submissions/5f1a5cf4-a30b-4f1a-8e49-d719e06e68db

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_57.hex_65.Thm_Formalism_L2_SG_Pf_SatGramActL_idT_act
import Theorems.hex_37.hex_74.Thm_Formalism_L2_SG_Pf_SatGramActL_act_inv_act
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_ef.hex_a0.Thm_Formalism_L2_SG_Pf_dcrel_of
import Theorems.hex_ed.hex_19.Thm_Formalism_L2_SG_Saturated_gval_act
import Theorems.hex_0e.hex_da.Thm_Formalism_L2_SG_Saturated_pd_act
import Theorems.hex_67.hex_27.Thm_Formalism_L2_SG_Saturated_sat_gen
import Theorems.hex_c5.hex_31.Thm_Formalism_L2_SG_TermDef_Gt_mk
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_4d.hex_e0.Thm_P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution (hGen : ∀ D : D7, Saturated.GenIso (VS D) D.R.rS (gS D))
    (hPD : ∀ D : D7, Saturated.PDIso D) : SMemLeft := by
  intro D X Y u u' t t' β hβ hl hl' hnn S hS ht
  obtain ⟨n, hn, n', hn', he⟩ := hnn
  obtain ⟨lam2, mem2, lam2', mem2', cls2⟩ := t'
  simp only at hl hl'
  subst hl hl'
  set t' : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') := ⟨t.lam, mem2, t.lam', mem2', cls2⟩ with ht'
  have hβA := (Saturated.mem_AutF.1 hβ).1
  have hβγ : β * t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem hβA.1 t.rep.2.2.1
  have hdc : DCRel t.lam (lf D (X.Fu u)) (mapLF (β * t.lin) (lf D (X.Fu u'))) (mapLF t'.lin (lf D (X.Fu u'))) :=
    Formalism.L2.SG.Pf.dcrel_of (lf D (X.Fu u)) (lf D (X.Fu u')) hβγ t'.rep.2.2.1
      ((Formalism.L2.SG.Pf.gmap_mul _ _ _).trans ((congrArg (Formalism.HermitianLatticesTheory.gmap β) t.rep.2.2.2.1).trans hβA.2)) hn hn' he
  have hP : ∀ x : Carrier (PD D t.lam (lf D (X.Fu u)) u'),
      PD D t.lam (lf D (X.Fu u)) u' (Saturated.act ⟨β, hβ⟩ x.1) := fun x => Saturated.pd_act (hPD D) ⟨β, hβ⟩ x.2
  let x : Carrier (PD D t.lam (lf D (X.Fu u)) u') := ⟨t.frame, t.rep.2.2.2.2⟩
  let c1 : Carrier (PD D t.lam (lf D (X.Fu u)) u') := ⟨Saturated.act ⟨β, hβ⟩ x.1, hP x⟩
  have hdc' : DCRel t.lam (lf D (X.Fu u)) c1.1 (mapLF t'.lin (lf D (X.Fu u'))) :=
    have e : c1.1 = mapLF (β * t.lin) (lf D (X.Fu u')) := (mapLF_mul_act hβ t.rep.2.2.1 (lf D (X.Fu u'))).symm
    e ▸ hdc
  have hc : t.toTerm.cls = mk t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') x := rfl
  have hc' : t'.toTerm.cls = mk t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') c1 :=
    (Quot.sound (r := Rel t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u'))
      (a := c1) (b := ⟨mapLF t'.lin (lf D (X.Fu u')), t'.rep.2.2.2.2⟩) hdc').symm
  have hΛ := (Y.rowsOK u).1 t.lam t.mem
  have hTF := Formalism.L2.SG.Closed.TermFun_holds D u u' (X.Fu u) t.lam hΛ
  have hG : t'.G = t.G := by
    have a1 : Gt t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u')
        (mk t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') c1) = Gval (lf D (X.Fu u)) c1.1 :=
      Gt_mk hTF.1 c1
    have a2 : Gt t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u')
        (mk t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') x) = Gval (lf D (X.Fu u)) x.1 :=
      Gt_mk hTF.1 x
    have a3 : Gval (lf D (X.Fu u)) c1.1 = Gval (lf D (X.Fu u)) x.1 := Saturated.gval_act ⟨β, hβ⟩ x.1
    exact (congrArg (Gt t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u')) hc').trans
      (a1.trans (a3.trans a2.symm))
  have hGt : Formalism.L2.SG.TermOp.Gt t' = Formalism.L2.SG.TermOp.Gt t := by
    unfold Formalism.L2.SG.TermOp.Gt; rw [hG]
  have hsat := Saturated.sat_gen (hGen D) hTF.2.2.2.1
  have hgen : t.generic → t'.generic := by
    intro h
    have := hsat.1 ⟨β, hβ⟩ x (hP x) h
    exact cast (congrArg (fun c => IsGen t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') (gS D) c) hc').symm this
  have hngen : ¬ t.generic → ¬ t'.generic := by
    intro h
    have := hsat.2 ⟨β, hβ⟩ x (hP x) h
    exact cast (congrArg (fun c => ¬ IsGen t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') (gS D) c) hc').symm this
  have hid : t'.isId → t.isId := by
    intro h
    have h' : IsIdT t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u')
        (mk t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') c1) :=
      cast (congrArg (fun c => IsIdT t.lam (lf D (X.Fu u)) (PD D t.lam (lf D (X.Fu u)) u') c) hc') h
    have hβi : β⁻¹ ∈ Saturated.AutF t.lam (lf D (X.Fu u)) := Saturated.inv_mem_AutF' hβ
    have hPi : ∀ y : Carrier (PD D t.lam (lf D (X.Fu u)) u'),
        PD D t.lam (lf D (X.Fu u)) u' (Saturated.act ⟨β⁻¹, hβi⟩ y.1) :=
      fun y => Saturated.pd_act (hPD D) ⟨β⁻¹, hβi⟩ y.2
    have h2 := idT_act hβi hPi h'
    have e : (⟨Saturated.act ⟨β⁻¹, hβi⟩ c1.1, hPi c1⟩ : Carrier (PD D t.lam (lf D (X.Fu u)) u')) = x :=
      Subtype.ext (act_inv_act hβ x.1)
    rw [e] at h2
    exact h2
  rcases hS with rfl | rfl | rfl
  · change Formalism.L2.SG.TermOp.Gt t ≠ 0 ∧ t.generic at ht
    show Formalism.L2.SG.TermOp.Gt t' ≠ 0 ∧ t'.generic
    rw [hGt]; exact ⟨ht.1, hgen ht.2⟩
  · change Formalism.L2.SG.TermOp.Gt t ≠ 0 ∧ ¬ t.generic at ht
    show Formalism.L2.SG.TermOp.Gt t' ≠ 0 ∧ ¬ t'.generic
    rw [hGt]; exact ⟨ht.1, hngen ht.2⟩
  · change Formalism.L2.SG.TermOp.Gt t = 0 ∧ ¬ t.isId at ht
    show Formalism.L2.SG.TermOp.Gt t' = 0 ∧ ¬ t'.isId
    rw [hGt]; exact ⟨ht.1, fun h => ht.2 (hid h)⟩
end Formalism.L2.SG.Pf.SatGramActL
