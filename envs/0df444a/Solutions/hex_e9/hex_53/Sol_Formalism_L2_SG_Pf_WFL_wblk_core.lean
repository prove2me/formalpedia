-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.wblk_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:36:10.746908+00:00
-- url     : https://prove2.me/submissions/5c8b7821-732d-4116-a31c-29ae1e9bc240

import Mathlib
import Definitions.hex_99.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLUnit
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_28.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BesselLevi
import Definitions.hex_6b.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ConcreteSettingExists
import Definitions.hex_0e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFromLoc
import Theorems.hex_27.hex_35.Thm_Formalism_L2_SG_Pf_WFL_split_S
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3d.hex_00.Thm_Formalism_L2_SG_Pf_WFL_HNset_of_inS
import Theorems.hex_d5.hex_cc.Thm_Formalism_L2_SG_Pf_WFL_Qm_zB
import Theorems.hex_0c.hex_d3.Thm_Formalism_L2_SG_Pf_WFL_conjQ_UJ
import Theorems.hex_8e.hex_6c.Thm_Formalism_L2_SG_Pf_WFL_hJ_crdA
import Theorems.hex_fa.hex_2e.Thm_Formalism_L2_SG_Pf_WFL_halfInt_of
import Theorems.hex_fc.hex_f5.Thm_Formalism_L2_SG_Pf_WFL_inWb_zB
import Theorems.hex_ee.hex_39.Thm_Formalism_L2_SG_Pf_WFL_interlace_of
import Theorems.hex_9d.hex_09.Thm_Formalism_L2_SG_Pf_WFL_isFrameJ_of
import Theorems.hex_71.hex_de.Thm_Formalism_L2_SG_Pf_WFL_lam_matchR
import Theorems.hex_d3.hex_98.Thm_Formalism_L2_SG_Pf_WFL_locPack
import Theorems.hex_b5.hex_94.Thm_Formalism_L2_SG_Pf_WFL_loc_norm_inv
import Theorems.hex_7f.hex_83.Thm_Formalism_L2_SG_Pf_WFL_quotRaw
import Theorems.hex_03.hex_73.Thm_Formalism_L2_SG_Pf_WFL_rev_N
import Theorems.hex_bb.hex_47.Thm_Formalism_L2_SG_Pf_WFL_rev_UW
import Theorems.hex_c5.hex_92.Thm_Formalism_L2_SG_Pf_WuDec_continuous_tens
import Theorems.hex_7b.hex_46.Thm_Formalism_L2_SG_Pf_WuDec_norm_tens
import Theorems.hex_74.hex_50.Thm_Formalism_L2_SG_Pf_WuDec_tens_smul
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_lamSH
import Theorems.hex_e5.hex_13.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_u
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_e6.hex_46.Thm_PI_ScPiBuildW_Rv_locFrame_e
import Theorems.hex_1a.hex_0b.Thm_PI_ScPiBuildW_Rv_locFrame_f
import Theorems.hex_ce.hex_54.Thm_PI_ScPiBuildW_Rv_locFrame_w
import Theorems.hex_62.hex_93.Thm_PI_ScPiBuildW_Rv_locFrame_z
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
import Theorems.hex_e8.hex_cc.Thm_bessel_levi_formula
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_e
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_f
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_w
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_z
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.ConcreteSettingExists
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hQK : QuotProdK) (hHN : LocHNProps) (hNU : NUnimodLoc) (hTens : TensInt) {D : D7}
    (hB : BesselNVGap) (hCW : CoefWeightedLoc) (hWl : WlocExists) (hGB : GapBigOfGapHyp D) (hG : GapHyp D)
    (I : AutInst) (ιE : I.E ≃+* D.host.E) (ιE_conj : ∀ x : I.E, ιE (star x) = D.host.conj (ιE x))
    (ιE_F : ∀ y : D.host.E, y ∈ D.host.F ↔ ∃ a : I.F, ιE (algebraMap I.F I.E a) = y)
    (bas : Module.Basis (Fin I.n) D.host.E (VS D).V) (J_eq : ∀ i j, ιE (I.J i j) = (VS D).hT (bas i) (bas j))
    (L_eq : ∀ x : Fin I.n → I.E, x ∈ I.L ↔ (∑ i, ιE (x i) • bas i) ∈ (VS D).L0)
    (pl : InfinitePlace I.F ≃ D.what₂.Tau) (φ_eq : ∀ v (x : I.E), I.φ v x = embS D (pl v) (ιE x))
    (n_eq : I.n = D.R.r) (eps_eq : ∀ v (i : Fin I.n), I.ε v i = epsS D.R (Fin.cast n_eq i))
    (L : UnitaryLatticeData D) (Ps : AdditiveCharacterData (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D))
    (Rf : ReferenceFrame (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D) L)
    (Bu : AutomorphicBundle (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D) Ps Rf)
    (Pi : RepresentationData (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D) L)
    (Mu : MuBlocks (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D) L) :
    Nonempty (WBlk (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D) L Bu Pi Mu) := by

  have hJc : ∀ v (p q : (VS D).V), hJ (I.ε v) (rv I v (crdOf I ιE bas p)) (rv I v (crdOf I ιE bas q)) =
      I.φ v (ιE.symm ((VS D).hT p q)) :=
    fun v p q => hJ_crdA (⟨I, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ : UnitaryGroupInstance D) v p q
  cases I with
  | mk F E cm n J J_herm J_det L0 L_span L_fg L_dual ε φ φ_over P P_unit P_spec topf_open topf_basis =>
  have hn : n = 2 * D.R.rS + D.R.k + 1 := n_eq.trans (dimS_eq D.R).symm
  subst hn

  set eV : InfinitePlace F → Fin D.R.rS → Fin (2 * D.R.rS + D.R.k + 1) → ℂ :=
    fun v a => rv _ v (crdOf _ ιE bas (L.eX a)) with heV
  set fV : InfinitePlace F → Fin D.R.rS → Fin (2 * D.R.rS + D.R.k + 1) → ℂ :=
    fun v a => rv _ v (crdOf _ ιE bas (L.fY a)) with hfV
  set zV : D.what₂.Word → InfinitePlace F → Fin (2 * D.R.rS + D.R.k + 1) → ℂ :=
    fun u v => rv _ v (crdOf _ ιE bas (L.zu u)) with hzV
  set TV : D.what₂.Word → ℝ := fun u => (((D.mem u).A.T : ℕ) : ℝ) with hTV
  have hT : ∀ u, 0 < TV u := fun u => Nat.cast_pos.mpr (D.mem u).A.T_prime.pos
  have hFr : ∀ u v, IsFrameJ (ε v) (eV v) (fV v) (Pi.wfr u v) (z0v (TV u) (zV u v)) := by
    intro u v
    refine isFrameJ_of (eV v) (fV v) (zV u v) (Pi.wfr u v) (hT u) (fun a b => ?_) (fun a b => ?_) (fun a b => ?_)
      (fun a => ?_) (fun a => ?_) ?_ (Pi.wfr_on u v) (fun c a => ((Pi.wfr_perp u v a).1 c).1)
      (fun c a => ((Pi.wfr_perp u v a).1 c).2) (fun a => (Pi.wfr_perp u v a).2)
    · rw [heV]; simp only; rw [hJc, L.ee]; simp
    · rw [hfV]; simp only; rw [hJc, L.ff]; simp
    · rw [heV, hfV]; simp only; rw [hJc, L.ef]; split_ifs <;> simp
    · rw [heV, hzV]; simp only; rw [hJc, (L.zu_orth u a).1]; simp
    · rw [hfV, hzV]; simp only; rw [hJc, (L.zu_orth u a).2]; simp
    · rw [hzV]; simp only; rw [hJc, L.zu_norm]; simp [hTV]

  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hke : Even D.R.k := D.R.k_even
  have hg : 0 < gD D := Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  have hε : ∀ v, ε v = eps48 D.R.k D.R.rS := fun v => funext fun i =>
    (eps_eq v i).trans (by simp [epsS, eps48])
  have hlamE : ∀ v, (fun i => lamS D.R (D.hc (pl v)) (Fin.cast n_eq i)) =
      lam48 D.R.k D.R.rS (fun i => ((D.hc (pl v)).v i : ℝ)) (fun j => ((D.hc (pl v)).b (Fin.cast (mEqR D.R) j) : ℝ)) :=
    fun v => funext fun i => lam_matchR D.R (D.hc (pl v)) i n_eq
  have hDS : ∀ v, IsDS (ε v) (lam48 D.R.k D.R.rS (fun i => ((D.hc (pl v)).v i : ℝ))
      (fun j => ((D.hc (pl v)).b (Fin.cast (mEqR D.R) j) : ℝ))) (Bu.σ v) := fun v => by
    rw [← hlamE v]; exact Bu.ds v
  have hwL : ∀ v, IsLowUnit (ε v) (lam48 D.R.k D.R.rS (fun i => ((D.hc (pl v)).v i : ℝ))
      (fun j => ((D.hc (pl v)).b (Fin.cast (mEqR D.R) j) : ℝ))) (Bu.σ v) (Bu.w v) := fun v => by
    rw [← hlamE v]; exact Bu.low v
  have hl : ∀ v, Formalism.QuantumDeterminants.IsHCParam (lam48 D.R.k D.R.rS (fun i => ((D.hc (pl v)).v i : ℝ))
      (fun j => ((D.hc (pl v)).b (Fin.cast (mEqR D.R) j) : ℝ))) := fun v => by
    have h := Formalism.MainNotions.S.Inh.obj_isHCParam_lamSH D.R (D.hc (pl v))
    have e : lamSH D.R (D.hc (pl v)) = lam48 D.R.k D.R.rS (fun i => ((D.hc (pl v)).v i : ℝ))
        (fun j => ((D.hc (pl v)).b (Fin.cast (mEqR D.R) j) : ℝ)) :=
      funext fun i => lam_matchR D.R (D.hc (pl v)) i (dimS_eq D.R)
    rwa [e] at h
  have hGap : ∀ v, GapBig D.R.k D.R.rS (fun j => ((D.hc (pl v)).b (Fin.cast (mEqR D.R) j) : ℝ)) :=
    fun v => hGB (mEqR D.R).symm hG (pl v)

  have hHset : ∀ u, Hset _ (Set.range (eC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L) ∪
      Set.range (fC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L) ∪
      {zC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L u}) =
      {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, (∀ a, uMat (s v) *ᵥ eV v a = eV v a) ∧
        (∀ a, uMat (s v) *ᵥ fV v a = fV v a) ∧ uMat (s v) *ᵥ zV u v = zV u v} := by
    intro u; ext s
    simp only [Hset, Set.mem_setOf_eq, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · intro h v
      exact ⟨fun a => h v _ (Or.inl (Or.inl ⟨a, rfl⟩)), fun a => h v _ (Or.inl (Or.inr ⟨a, rfl⟩)),
        h v _ (Or.inr rfl)⟩
    · rintro h v x ((⟨a, rfl⟩ | ⟨a, rfl⟩) | rfl)
      · exact (h v).1 a
      · exact (h v).2.1 a
      · exact (h v).2.2
  have hQ := fun u => quotRaw hQK hHN hNU eV fV (zV u) (Pi.wfr u) (hT u) (hFr u) (Mu.muN u) (Mu.muH u) (Mu.nuQ u)
    (Mu.muN_haar u) (by have h := Mu.muH_haar u; rw [hHset u] at h; exact h) (Mu.nuQ_weil u)
  choose μS νl C hC0 hCt hloc hK using hQ

  have hP := fun u v => locPack hB hCW hWl (hε v) hk hke (hT u) hg
    (Formalism.MainNotions.S.Inh.obj_isHCParam_u D.R (D.hcW u (pl v))) (hl v)
    (interlace_of D.R (D.hc (pl v)) (D.hcW u (pl v)) (D.hcW_v u (pl v)) (D.hcW_b u (pl v)))
    (halfInt_of D.R (D.hc (pl v)) (D.hcW u (pl v))) (hGap v) (z := zV u v) rfl (hFr u v) (hDS v) (hwL v)
    (Pi.piLoc_type u v) (hloc u v).1 (hloc u v).2
  choose Wl hWc hWe hWr hW1 hW2 hWw hWα using hP

  classical
  have hne : Nonempty (InfinitePlace F) := ⟨pl.symm (D.eTau.symm (Classical.arbitrary _))⟩
  let v0 : InfinitePlace F := Classical.arbitrary _
  let cU : D.what₂.Word → ℂ := fun u => (((C u).toReal ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let cv : D.what₂.Word → InfinitePlace F → ℂ := fun u v => if v = v0 then cU u else 1
  have hcv : ∀ u, ∏ v, cv u v = cU u := fun u => by simp [cv, Finset.prod_ite_eq']
  let Wloc : ∀ u v, Formalism.REAL.UJ (ε v) → Pi.Vloc u v := fun u v y => cv u v • Wl u v y
  have hWlc : ∀ u v, Continuous (Wloc u v) := fun u v => (hWc u v).const_smul (cv u v)

  have hinv : ∀ u v, ∀ s ∈ HNset (ε v) (eV v) (fV v) (Pi.wfr u v) (z0v (TV u) (zV u v)) (zBv D.R.k D.R.rS (TV u)),
      ∀ y, ‖Wloc u v (s * y)‖ₑ = ‖Wloc u v y‖ₑ := by
    intro u v s hs y
    simp only [Wloc, enorm_smul]
    rw [show ‖Wl u v (s * y)‖ₑ = ‖Wl u v y‖ₑ by
      simp only [enorm_eq_nnnorm]
      congr 1
      exact NNReal.eq (loc_norm_inv (hT u) (hFr u v) (Pi.piLoc_type u v) (hWe u v) hs y)]
  have hnorm : ∀ u (x : ∀ v, Formalism.REAL.UJ (ε v)),
      ‖Pi.tensU u (fun v => Wloc u v (x v))‖ₑ = ∏ v, ‖Wloc u v (x v)‖ₑ := by
    intro u x
    simp only [enorm_eq_nnnorm]
    rw [← ENNReal.coe_finset_prod]
    congr 1
    exact NNReal.eq (by push_cast; exact Formalism.L2.SG.Pf.WuDec.norm_tens (Pi.tensU_inner u) _)
  refine ⟨⟨fun u x => Pi.tensU u (fun v => Wloc u v (x v)), fun u => ?_, Wloc, hWlc, fun u x => rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs x
    have hsv : ∀ v, ∃ h ∈ UWset D.R.k D.R.rS (zBv D.R.k D.R.rS (TV u)), ∃ m ∈ Nset D.R.k D.R.rS,
        Qi (ε v) (eV v) (fV v) (Pi.wfr u v) (z0v (TV u) (zV u v)) * uMat (s v) *
          Qm (eV v) (fV v) (Pi.wfr u v) (z0v (TV u) (zV u v)) = h * m :=
      fun v => HNset_of_inS (fun k r T hT s hs h1 h2 => bessel_levi_formula k r T hT s hs h1 h2) (hFr u v) (hT u)
        (Qm_zB (hT u) _) (hs v)
    choose hB hhB mB hmB hsm using hsv
    let gH : ∀ v, Formalism.REAL.UJ (ε v) := fun v => toUJ _ (conjQ_UJ (hFr u v) (hhB v).1)
    let gN : ∀ v, Formalism.REAL.UJ (ε v) := fun v => toUJ _ (conjQ_UJ (hFr u v) (hmB v).1)
    have hsplit : s = gH * gN := funext fun v => split_S (hFr u v) (s v) (hsm v) _ _
    have hfixv : ∀ v, (∀ a, uMat (gH v) *ᵥ eV v a = eV v a) ∧ (∀ a, uMat (gH v) *ᵥ fV v a = fV v a) ∧
        uMat (gH v) *ᵥ zV u v = zV u v := fun v => rev_UW (hFr u v) (Qm_zB (hT u) _) (hhB v)
    have hgH : gH ∈ Hset _ (Set.range (eC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L) ∪
        Set.range (fC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L) ∪
        {zC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L u}) := by
      intro v y hy
      rcases hy with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hy)
      · exact (hfixv v).1 a
      · exact (hfixv v).2.1 a
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact (hfixv v).2.2
    have hgN : ∀ v, InN (ε v) (eV v) (zV u v) (uMat (gN v)) := fun v =>
      rev_N (hFr u v) (Qm_zB (hT u) _) (inWb_zB _) (hmB v)
    have hgHS : gH ∈ Sinf _ (eC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L)
        (zC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L u) := by
      intro v
      refine ⟨fun a => ?_, ?_⟩
      · have : (uMat (gH v) - 1) *ᵥ eV v a = 0 := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, (hfixv v).1 a, sub_self]
        exact this ▸ Submodule.zero_mem _
      · have : (uMat (gH v) - 1) *ᵥ zV u v = 0 := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, (hfixv v).2.2, sub_self]
        exact this ▸ Submodule.zero_mem _
    have hgNS : gN ∈ Sinf _ (eC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L)
        (zC ⟨_, ιE, ιE_conj, ιE_F, bas, J_eq, L_eq, pl, φ_eq, n_eq, eps_eq⟩ L u) := fun v => (hgN v).1
    obtain ⟨-, hmul, -, hNtriv, -⟩ := Pi.piU_rep u
    have hpiU : Pi.piU u s = Pi.piU u gH := by
      rw [hsplit, hmul gH hgHS gN hgNS, hNtriv gN hgN, mul_one]
    have hL : (fun v => Wloc u v ((s * x) v)) = fun v =>
        (cv u v * psiR (ε v) (gD D) (eV v) (fV v) (zV u v) (uMat (s v))) •
          piB (ε v) (eV v) (fV v) (Pi.wfr u v) (z0v (TV u) (zV u v)) (Pi.piLoc u v) (hB v) (Wl u v (x v)) := by
      funext v
      show cv u v • Wl u v (s v * x v) = _
      rw [hWe u v (s v) (x v) (hB v) (hhB v) (mB v) (hmB v) (hsm v), smul_smul]
    have hR : Pi.piU u s (Pi.tensU u (fun v => Wloc u v (x v))) = Pi.tensU u (fun v => cv u v •
        piB (ε v) (eV v) (fV v) (Pi.wfr u v) (z0v (TV u) (zV u v)) (Pi.piLoc u v) (hB v) (Wl u v (x v))) := by
      rw [hpiU, Pi.tensU_equiv u gH hgH]
      congr 1; funext v
      show Pi.piLoc u v _ (cv u v • Wl u v (x v)) = _
      rw [map_smul]; rfl
    show Pi.tensU u (fun v => Wloc u v ((s * x) v)) = _ • Pi.piU u s (Pi.tensU u (fun v => Wloc u v (x v)))
    rw [hL, hR, Formalism.L2.SG.Pf.WuDec.tens_smul (Pi.tensU_inner u), Formalism.L2.SG.Pf.WuDec.tens_smul (Pi.tensU_inner u),
      smul_smul, Finset.prod_mul_distrib, mul_comm (∏ v, cv u v)]
    rfl
  · intro x
    let G : ∀ v, Formalism.REAL.UJ (ε v) → Pi.Vloc u v := fun v t => cv u v •
      ((((fdegOf (Formalism.REAL.muG (ε v)) (Bu.σ v) (Bu.w v) : ℝ) : ℂ) * star ⟪Bu.w v, Bu.σ v (uMat t) (Bu.w v)⟫_ℂ) •
        Wl u v (x v * t))
    have hGi : ∀ v, Integrable (G v) (Formalism.REAL.muG (ε v)) := fun v => ((hWr u v (x v)).1).smul (cv u v)
    obtain ⟨hint, hval⟩ := hTens (InfinitePlace F) (fun v => Formalism.REAL.UJ (ε v)) (fun v => Formalism.REAL.muG (ε v))
      (Pi.Vloc u) (Pi.Vpi u) (Pi.tensU u) (Pi.tensU_inner u) (Pi.tensU_span u) G hGi
    have hpt : ∀ y : ∀ v, Formalism.REAL.UJ (ε v),
        Formalism.L2.SG.ProjRows.phInf _ Bu.σ Bu.w (fun v => fdegOf (Formalism.REAL.muG (ε v)) (Bu.σ v) (Bu.w v)) y •
          Pi.tensU u (fun v => Wloc u v ((x * y) v)) = Pi.tensU u (fun v => G v (y v)) := by
      intro y
      have hG : (fun v => G v (y v)) = fun v => (cv u v * ((((fdegOf (Formalism.REAL.muG (ε v)) (Bu.σ v) (Bu.w v) : ℝ) : ℂ) *
          star ⟪Bu.w v, Bu.σ v (uMat (y v)) (Bu.w v)⟫_ℂ))) • Wl u v (x v * y v) := by
        funext v; simp only [G]; rw [smul_smul]
      have hW' : (fun v => Wloc u v ((x * y) v)) = fun v => cv u v • Wl u v (x v * y v) := rfl
      rw [hG, hW', Formalism.L2.SG.Pf.WuDec.tens_smul (Pi.tensU_inner u), Formalism.L2.SG.Pf.WuDec.tens_smul (Pi.tensU_inner u),
        smul_smul, Finset.prod_mul_distrib]
      congr 1
      simp only [Formalism.L2.SG.ProjRows.phInf, Formalism.L2.SG.ProjRows.mInf, Complex.ofReal_prod, star_prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => by rw [mul_comm _ (cv u v)]
    refine ⟨hint.congr (ae_of_all _ fun y => (hpt y).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ hpt), hval]
    congr 1; funext v
    simp only [G]
    rw [integral_smul, (hWr u v (x v)).2]
  · exact (Formalism.L2.SG.Pf.WuDec.continuous_tens (Pi.tensU_inner u)).comp
      (continuous_pi fun v => (hWlc u v).comp (continuous_apply v))
  ·
    rw [lintegral_congr (fun x => hnorm u x),
      hK u (fun v y => ‖Wloc u v y‖ₑ) (fun v => (hWlc u v).enorm.measurable) (fun v s hs y => hinv u v s hs y)]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (hCt u)) (ENNReal.prod_lt_top fun v _ => ?_)
    simp only [Wloc, enorm_smul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    exact ENNReal.mul_lt_top enorm_lt_top (hW1 u v)
  ·
    have h2 : ∀ x : ∀ v, Formalism.REAL.UJ (ε v), ‖Pi.tensU u (fun v => Wloc u v (x v))‖ₑ ^ 2 =
        ∏ v, ‖Wloc u v (x v)‖ₑ ^ 2 := fun x => by rw [hnorm u x, Finset.prod_pow]
    rw [lintegral_congr h2,
      hK u (fun v y => ‖Wloc u v y‖ₑ ^ 2) (fun v => ((hWlc u v).enorm.measurable.pow_const 2))
        (fun v s hs y => by show ‖Wloc u v (s * y)‖ₑ ^ 2 = ‖Wloc u v y‖ₑ ^ 2; rw [hinv u v s hs y])]
    have hloc2 : ∀ v, ∫⁻ y, ‖Wloc u v y‖ₑ ^ 2 ∂(νl u v) = ‖cv u v‖ₑ ^ 2 := fun v => by
      simp only [Wloc, enorm_smul, mul_pow]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top), hW2 u v, mul_one]
    simp only [hloc2]
    rw [Finset.prod_pow]
    have hcU : ∏ v, ‖cv u v‖ₑ = ‖cU u‖ₑ := by
      rw [← hcv u]; simp only [enorm_eq_nnnorm]; rw [← ENNReal.coe_finset_prod]; congr 1; rw [nnnorm_prod]
    rw [hcU]
    have ht : 0 < (C u).toReal := ENNReal.toReal_pos (hC0 u) (hCt u)
    have he : ‖cU u‖ₑ ^ 2 = (C u)⁻¹ := by
      have hnn : 0 ≤ (C u).toReal ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
      rw [show ‖cU u‖ₑ = ENNReal.ofReal ((C u).toReal ^ (-(1 / 2 : ℝ))) by
        rw [← ofReal_norm_eq_enorm]; simp only [cU]; rw [Complex.norm_real, Real.norm_of_nonneg hnn]]
      rw [← ENNReal.ofReal_pow hnn, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_toReal (hCt u)]
    rw [he, ENNReal.mul_inv_cancel (hC0 u) (hCt u)]
end Formalism.L2.SG.Pf.WFL
