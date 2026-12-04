-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sCompact_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:06:41.377232+00:00
-- url     : https://prove2.me/submissions/68a25b19-66a3-43a9-b440-a7ebfa57a432

import Mathlib
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_SG_Pf_Sinf_conj_ninf
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_QuadAdj_exists_rep
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_83.hex_16.Thm_Formalism_L2_SG_Closed_ClassFin_holds
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_76.hex_38.Thm_Formalism_L2_SG_Pf_SlabCoverPf_hfin_sfin
import Theorems.hex_de.hex_2c.Thm_Formalism_L2_SG_Pf_hfin_sfin
import Theorems.hex_8f.hex_39.Thm_Formalism_L2_SG_Pf_hinf_compact
import Theorems.hex_90.hex_9d.Thm_Formalism_L2_SG_Pf_level_subgroup_compact_open
import Theorems.hex_db.hex_b7.Thm_Formalism_L2_SG_Pf_nfin_sfin
import Theorems.hex_bc.hex_b0.Thm_Formalism_L2_SG_Pf_ninf_sinf
import Theorems.hex_bb.hex_0f.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfinConj_holds
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_32.hex_ff.Thm_PI_Residue_exists_rep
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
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
open MeasureTheory Measure NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped ENNReal Pointwise
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Sinf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hFL : FinLevi X u) (hNO : NOCocompact X u) (hND : NDenseAt X u) : SCompact X u := by
  classical
  have hK := Formalism.L2.SG.Closed.level_subgroup_is_group X
  have hCF := Formalism.L2.SG.Closed.ClassFin_holds X u hK
  unfold Cut.ClassFin at hCF
  have hsurj : ∀ c : Formalism.L2.SG.ColsDim.Classes (iotaF X u) (Ku X u hK),
      ∃ g : Hfin X u, DoubleCoset.mk (iotaF X u).range (Ku X u hK) g = c := by
    intro c
    induction c using Quotient.inductionOn' with
    | h g => exact ⟨g, rfl⟩
  choose sr hsr using hsurj
  haveI := Fintype.ofFinite (Formalism.L2.SG.ColsDim.Classes (iotaF X u) (Ku X u hK))
  obtain ⟨CN, hCN, hNcov⟩ := hNO
  have hK2c : IsCompact X.K2 := (level_subgroup_compact_open X).2
  have hK2o : IsOpen X.K2 := (level_subgroup_compact_open X).1
  set KK : Set X.B.I.Gf := (fun k => X.xu u * k * (X.xu u)⁻¹) '' X.K2 with hKKdef
  have hKK : IsCompact KK :=
    hK2c.image ((continuous_const_mul _).mul continuous_const)
  set CH : Set X.B.I.Gf := ⋃ c, (fun k => ((sr c : Hfin X u) : X.B.I.Gf) * k) '' KK with hCHdef
  have hCH : IsCompact CH := isCompact_iUnion fun c => hKK.image (continuous_const_mul _)
  have hKKmem : ∀ k, (X.xu u)⁻¹ * k * X.xu u ∈ X.K2 → k ∈ KK := by
    intro k hk
    exact ⟨_, hk, by group⟩
  refine ⟨(CN * (Hinf X u : Set X.B.I.Ginf)) ×ˢ (KK * CH), (hCN.mul (hinf_compact X u)).prod (hKK.mul hCH), ?_⟩
  intro y hy1 hy2
  obtain ⟨hi, hhi, ni, hni, hyi⟩ := Sinf.levi X u hy1
  obtain ⟨hf, nf, hnf, hyf⟩ := hFL y.2 hy2
  obtain ⟨⟨γ', κ⟩, hrep⟩ := Formalism.UG.P.exists_rep (iotaF X u).range (Ku X u hK) sr hsr hf
  obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.1 γ'.2
  set c := DoubleCoset.mk (iotaF X u).range (Ku X u hK) hf with hc
  set g0 : X.B.I.GA := (γ : X.B.I.GA) with hg0
  have hg0G : g0 ∈ Gam X u := γ.2
  have hg0F : g0 ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I := (Subgroup.mem_inf.1 hg0G).1
  have hg0H := Subgroup.mem_prod.1 (Subgroup.mem_inf.1 hg0G).2
  have hhf : (hf : X.B.I.Gf) = g0.2 * ((sr c : Hfin X u) : X.B.I.Gf) * ((κ : Hfin X u) : X.B.I.Gf) := by
    have e := congrArg Subtype.val hrep
    rw [← hγ] at e
    exact e

  set ai : X.B.I.Ginf := g0.1⁻¹ * hi with hai
  have hai_H : ai ∈ Hinf X u := (Hinf X u).mul_mem ((Hinf X u).inv_mem hg0H.1) hhi
  set mi : X.B.I.Ginf := ai * ni * ai⁻¹ with hmi
  have hmi_N : mi ∈ X.NinfU u := Sinf.conj_ninf X u hai_H hni
  set af : Hfin X u := sr c * (κ : Hfin X u) with haf
  set mf : X.B.I.Gf := (af : X.B.I.Gf) * nf * (af : X.B.I.Gf)⁻¹ with hmf
  have hmf_N : mf ∈ X.NfinU u := (Cut.nfinConj_holds X u af nf hnf).1

  set U : Set X.B.I.Gf := {w | (X.xu u)⁻¹ * (w⁻¹ * mf) * X.xu u ∈ X.K2} with hUdef
  have hUo : IsOpen U :=
    hK2o.preimage ((continuous_const.mul (continuous_inv.mul continuous_const)).mul continuous_const)
  have hmfU : mf ∈ U := by
    show (X.xu u)⁻¹ * (mf⁻¹ * mf) * X.xu u ∈ X.K2
    simpa using hK.1
  obtain ⟨ν, hνF, hν1, hν2, hνU⟩ := hND mf hmf_N U hUo hmfU

  have hνm : ν.1⁻¹ * mi ∈ X.NinfU u :=
    (NinfSub X.eR (X.zR u)).mul_mem ((NinfSub X.eR (X.zR u)).inv_mem hν1) hmi_N
  obtain ⟨s, hs, cN, hcN, hsc⟩ := hNcov _ hνm
  obtain ⟨γs, hγsF, hγs1, hγsN, hγsNf, hγsK⟩ := hs

  refine ⟨g0 * ν * γs, ?_, (cN * ai, (γs.2⁻¹ * ν.2⁻¹ * mf) * (af : X.B.I.Gf)), ⟨?_, ?_⟩, ?_⟩
  · refine Subgroup.mem_inf.2 ⟨(Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I).mul_mem
      ((Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I).mul_mem hg0F hνF) hγsF, ?_⟩
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_))
      (Subgroup.subset_closure ?_)
    · exact ⟨hinf_le_sinf X u _ hg0H.1, hfin_sfin X u ⟨g0.2, hg0H.2⟩⟩
    · exact ⟨ninf_sinf X u hν1, nfin_sfin X u hν2⟩
    · exact ⟨ninf_sinf X u (hγs1 ▸ hγsN), nfin_sfin X u hγsNf⟩
  · exact Set.mul_mem_mul hcN hai_H
  · refine Set.mul_mem_mul (hKKmem _ ?_) ?_
    · have e : (X.xu u)⁻¹ * (γs.2⁻¹ * ν.2⁻¹ * mf) * X.xu u =
          ((X.xu u)⁻¹ * γs.2 * X.xu u)⁻¹ * ((X.xu u)⁻¹ * (ν.2⁻¹ * mf) * X.xu u) := by group
      rw [e]
      exact hK.2.1 _ (hK.2.2.1 _ hγsK) _ hνU
    · refine Set.mem_iUnion.2 ⟨c, (κ : Hfin X u), hKKmem _ κ.2, ?_⟩
      simp [haf]
  · have hsc' : ν.1⁻¹ * mi = γs.1 * cN := by rw [hsc, hγs1]
    refine Prod.ext ?_ ?_
    · show y.1 = g0.1 * ν.1 * γs.1 * (cN * ai)
      have e : g0.1 * ν.1 * γs.1 * (cN * ai) = g0.1 * ν.1 * (γs.1 * cN) * ai := by group
      rw [e, ← hsc', hyi, hmi, hai]
      group
    · show y.2 = g0.2 * ν.2 * γs.2 * (γs.2⁻¹ * ν.2⁻¹ * mf * (af : X.B.I.Gf))
      rw [hyf, hhf, hmf, haf]
      simp only [Subgroup.coe_mul]
      group
end Formalism.L2.SG.Pf
