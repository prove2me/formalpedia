-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovTie.covolSum_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:10:36.340496+00:00
-- url     : https://prove2.me/submissions/8cbfa0d8-6095-43a1-b890-230dd8856dd1

import Definitions.hex_4d.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovSum
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovTie
import Theorems.hex_23.hex_0b.Thm_Formalism_L2_S_S7_ZsCovTie_isFund_image
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c9.hex_12.Thm_Formalism_BasicNotions_sig_sum
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts
import Theorems.hex_21.hex_82.Thm_Formalism_IndefR_Eqv_gf_facts
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_b1.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_vol_eq_mass_of_indep
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_61.hex_ec.Thm_Formalism_L2_S_S7_IwasawaCovolume_volgU_pos
import Theorems.hex_74.hex_2a.Thm_Formalism_L2_S_S7_UnfoldingVolume_fd_isFund
import Theorems.hex_f7.hex_79.Thm_Formalism_L2_S_S7_ZsCovMeas_isVolMeas_muV
import Theorems.hex_f6.hex_38.Thm_Formalism_L2_S_S7_ZsCovSum_FD_meas
import Theorems.hex_b2.hex_dc.Thm_Formalism_L2_S_S7_ZsCovSum_blockEquiv
import Theorems.hex_7e.hex_03.Thm_Formalism_L2_S_S7_ZsCovSum_muA_FD
import Theorems.hex_db.hex_ca.Thm_Formalism_L2_S_S7_ZsCovSum_volgU_eq_Icc
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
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
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ab.hex_7c.Thm_PI_WAU_Cpt_isCompact_Kset
import Theorems.hex_8a.hex_9c.Thm_PI_WAU_kset_open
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : Formalism.IndefR.Eqv.UI.Frames D V)
namespace Formalism.L2.S.S7.ZsCovTie
theorem _root_.solution (X : Formalism.MainNotions.BridgeLemma.CData) (hX : X.I = Formalism.IndefR.Eqv.UI.instV fr)
    (hΛ : fr.Λ = Formalism.IndefR.Eqv.UI.Lv D V) {P Q : ℕ} (hV : V.SigOK) (hs : ∀ τ, V.sig τ = (P, Q))
    (hε : ∀ v, (Finset.univ.filter fun i => fr.ε v i = true).card = P)
    (hT : VolTie D) (hI : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolSigIndep D) (hC : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D V.rank)
    (hcd : cdScaleTie D) (hCG : ∀ v, Formalism.MainNotions.S.Gauge.CdGauge D V.rank (fr.ε v))
    (hVU : Formalism.MainNotions.S.Gauge.VolUn V.rank) :
    Formalism.MainNotions.FundamentalDomainUnfolding.CovolSum X (IwasawaCovolume.covolR X) := by
  have key : ∀ (ys : Finset (Formalism.IndefR.Eqv.UI.instV fr).Gf)
      (Dy : (Formalism.IndefR.Eqv.UI.instV fr).Gf → Set (Formalism.IndefR.Eqv.UI.instV fr).Ginf),
      Formalism.MainNotions.FundamentalDomainUnfolding.ClassReps (Formalism.IndefR.Eqv.UI.instV fr) ys →
      (∀ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.IsFundInf (Formalism.IndefR.Eqv.UI.instV fr) y
        (Formalism.MainNotions.FundamentalDomainUnfolding.muInf (Formalism.IndefR.Eqv.UI.instV fr)) (Dy y)) →
      ∑ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.muInf (Formalism.IndefR.Eqv.UI.instV fr) (Dy y) =
        ENNReal.ofReal ((Formalism.IndefR.Eqv.UI.instV fr).gaugeU *
          (IwasawaCovolume.volgU V.rank ^ Fintype.card (InfinitePlace D.host.F) * massI D V.rank)) := by
    intro ys Dy hys hD
    obtain ⟨g1, g2, g3⟩ := Formalism.IndefR.Eqv.gf_facts fr
    obtain ⟨k1, k2, k3, k4, k5⟩ := Formalism.IndefR.Eqv.ga_facts D V
    set ν : Measure (Formalism.IndefR.Eqv.UI.instV fr).Gf := Measure.haar with hν
    have hKc : IsCompact (Formalism.IndefR.Eqv.UI.instV fr).Kset := PI.WAU.Cpt.isCompact_Kset (Formalism.IndefR.Eqv.UI.instV fr)
    have hKo : IsOpen (Formalism.IndefR.Eqv.UI.instV fr).Kset := PI.WAU.kset_open (Formalism.IndefR.Eqv.UI.instV fr)
    have hk0 : ν (Formalism.IndefR.Eqv.UI.instV fr).Kset ≠ 0 := (hKo.measure_pos ν ⟨1, UnfoldingVolume.kone (Formalism.IndefR.Eqv.UI.instV fr)⟩).ne'
    have hkt : ν (Formalism.IndefR.Eqv.UI.instV fr).Kset ≠ ⊤ := hKc.measure_lt_top.ne
    set μf : Measure (Formalism.IndefR.Eqv.UI.instV fr).Gf := (ν (Formalism.IndefR.Eqv.UI.instV fr).Kset)⁻¹ • ν with hμfdef
    have hμf : μf.IsHaarMeasure :=
      Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr hkt) (ENNReal.inv_ne_top.mpr hk0)
    have hK1 : μf (Formalism.IndefR.Eqv.UI.instV fr).Kset = 1 := by
      rw [hμfdef, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hk0 hkt]

    have hg : ∀ v, (D.s.cdScale V.rank (fr.ε v) : ℝ) * Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) *
        IwasawaCovolume.volgU V.rank = 1 := by
      intro v
      have h := hCG v
      unfold Formalism.MainNotions.S.Gauge.CdGauge at h
      rw [hVU, ← ZsCovSum.volgU_eq_Icc] at h
      exact h
    have hc0 : ∀ v, D.s.cdScale V.rank (fr.ε v) ≠ 0 := by
      intro v h0
      have h := hg v
      rw [h0] at h
      simp at h
    have hw := IwasawaCovolume.volgU_pos V.rank
    have hgpos : ∀ v, 0 < Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) := by
      intro v
      have h : ((D.s.cdScale V.rank (fr.ε v) : ℝ) * IwasawaCovolume.volgU V.rank) * Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) = 1 := by
        rw [← hg v]; ring
      exact pos_of_mul_pos_right (h ▸ one_pos) (mul_nonneg (D.s.cdScale V.rank (fr.ε v)).2 hw.le)

    have hn : P + Q = V.rank := by
      have := Formalism.BasicNotions.sig_sum V hV D.host.φ₀
      rw [hs] at this
      exact this
    choose e h1 h2 using fun v => ZsCovSum.blockEquiv (fr.ε v) (hε v) hn

    have hvol := ZsCovMeas.isVolMeas_muV fr hcd hΛ e h1 h2 hc0 μf hK1
    have hFD := UnfoldingVolume.fd_isFund (Formalism.IndefR.Eqv.UI.instV fr) μf ys hys Dy hD
    have hF := isFund_image fr hc0 μf (ZsCovSum.FD_meas (Formalism.IndefR.Eqv.UI.instV fr) ys Dy hD) hFD
    have htie : ZsCovMeas.muV fr μf (Formalism.IndefR.Eqv.UI.brg fr '' UnfoldingVolume.FD (Formalism.IndefR.Eqv.UI.instV fr) ys Dy) =
        ENNReal.ofReal (D.vol V) := ((hT V P Q hV hs).2 _ hvol).2 _ hF
    have hvm := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.vol_eq_mass_of_indep D V.rank hT hI hC V P Q hV hs rfl
    have hmu : ZsCovMeas.muV fr μf (Formalism.IndefR.Eqv.UI.brg fr '' UnfoldingVolume.FD (Formalism.IndefR.Eqv.UI.instV fr) ys Dy) =
        ZsCovMeas.cdProd fr * ∑ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.muInf (Formalism.IndefR.Eqv.UI.instV fr) (Dy y) := by
      rw [ZsCovMeas.muV, Measure.smul_apply, smul_eq_mul]
      congr 1
      refine ((Formalism.IndefR.Eqv.UI.brg fr).toHomeomorph.toMeasurableEquiv.map_apply _).trans ?_
      refine (congrArg _ (Set.preimage_image_eq _ (Formalism.IndefR.Eqv.UI.brg fr).injective)).trans ?_
      rw [ZsCovSum.muA_FD (Formalism.IndefR.Eqv.UI.instV fr) μf ys hys Dy hD, hK1, one_mul]
    rw [hmu, hvm] at htie

    have hm0 : 0 ≤ massI D V.rank := hvm ▸ (D.vol_pos V).le
    have hG : (Formalism.IndefR.Eqv.UI.instV fr).gaugeU * IwasawaCovolume.volgU V.rank ^ Fintype.card (InfinitePlace D.host.F) =
        ∏ v : InfinitePlace D.host.F, (Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) * IwasawaCovolume.volgU V.rank) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rfl
    have hG0 : ∀ v : InfinitePlace D.host.F, 0 ≤ Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) * IwasawaCovolume.volgU V.rank :=
      fun v => (mul_pos (hgpos v) hw).le
    have hone : ZsCovMeas.cdProd fr * ENNReal.ofReal
        (∏ v : InfinitePlace D.host.F, (Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) * IwasawaCovolume.volgU V.rank)) = 1 := by
      rw [ENNReal.ofReal_prod_of_nonneg fun v _ => hG0 v, ZsCovMeas.cdProd, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun v _ => ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← mul_assoc, hg v,
        ENNReal.ofReal_one]
    calc ∑ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.muInf (Formalism.IndefR.Eqv.UI.instV fr) (Dy y)
        = (ZsCovMeas.cdProd fr * ∑ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.muInf (Formalism.IndefR.Eqv.UI.instV fr) (Dy y)) *
            ENNReal.ofReal (∏ v : InfinitePlace D.host.F,
              (Formalism.MainNotions.S.Gauge.gaugeU (fr.ε v) * IwasawaCovolume.volgU V.rank)) := by
          rw [mul_comm (ZsCovMeas.cdProd fr), mul_assoc, hone, mul_one]
      _ = ENNReal.ofReal (massI D V.rank) * ENNReal.ofReal ((Formalism.IndefR.Eqv.UI.instV fr).gaugeU *
            IwasawaCovolume.volgU V.rank ^ Fintype.card (InfinitePlace D.host.F)) := by
          rw [htie, hG]
      _ = ENNReal.ofReal ((Formalism.IndefR.Eqv.UI.instV fr).gaugeU * (IwasawaCovolume.volgU V.rank ^ Fintype.card (InfinitePlace D.host.F) *
            massI D V.rank)) := by
          rw [← ENNReal.ofReal_mul hm0]
          congr 1
          ring
  have gen : ∀ J : AutInst, J = Formalism.IndefR.Eqv.UI.instV fr → ∀ (ys : Finset J.Gf) (Dy : J.Gf → Set J.Ginf),
      Formalism.MainNotions.FundamentalDomainUnfolding.ClassReps J ys → (∀ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.IsFundInf J y (Formalism.MainNotions.FundamentalDomainUnfolding.muInf J) (Dy y)) →
      ∑ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.muInf J (Dy y) ≤ ENNReal.ofReal (J.gaugeU * (IwasawaCovolume.volgU J.n ^
        Fintype.card (InfinitePlace J.F) * Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm J.E J.n) (Formalism.MainNotions.StandardLattice.stdLat J.E J.n))) := by
    rintro J rfl ys Dy hys hD
    exact (key ys Dy hys hD).le
  unfold Formalism.MainNotions.FundamentalDomainUnfolding.CovolSum IwasawaCovolume.covolR
  exact gen X.I hX
end Formalism.L2.S.S7.ZsCovTie
