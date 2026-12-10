-- Prove2me | solution 1 for GlobalTheory.vector_moved_by_K1Depth_twiceM_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:19:01.67411+00:00
-- url     : https://prove2.me/submissions/c30b21d5-3025-416c-b0c8-9d1416ad70a3

import Mathlib
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d8.hex_eb.Def_Formalism_LocalToGlobal_Columns_XtSumSingle
import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_40.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiTop
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem
import Theorems.hex_bd.hex_08.Thm_Formalism_L2_Col_redP_natCast_eq_zero
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_12.hex_ec.Thm_Formalism_L2_Col_residue_linearEquiv_apply_eq_sum
import Theorems.hex_0f.hex_0c.Thm_Formalism_L2_Col_tlq_sum_split
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_29.hex_1d.Thm_Formalism_L2_Ker_LLz_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_b7.hex_f2.Thm_PI_TwChrOne_Pf_reduction_mul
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker NumberField IsDedekindDomain Classical
noncomputable section
open GlobalTheory
open Module Matrix
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {N M cc : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hMc : 2 * M ≤ cc)
    {g : Sp E N ≃ₗ[E] Sp E N} (hg : IsKOneType P q cc g) (v : Sp E N)
    (hvX : ∀ i : Fin N, i.1 < N - 1 → IntAt P (v i)) (hvL : IntAt P ((q : E) ^ M * v ⟨N - 1, by omega⟩)) :
    (∀ i : Fin N, i.1 < N - 1 → IntAt P (g v i) ∧
      redP P (g v i) = ∑ j : Fin (N - 1), redP P (g (Pi.single ⟨j.1, by omega⟩ 1) i) * redP P (v ⟨j.1, by omega⟩)) ∧
    IntAt P ((((q : E) ^ M)⁻¹) * (g v ⟨N - 1, by omega⟩ - v ⟨N - 1, by omega⟩)) := by
  obtain ⟨hgI, hgB, hgD⟩ := hg
  have hI : ∀ i j, IntAt P (g (Pi.single j 1) i) := fun i j => (ciMem_stdAt P _).1 ((hgI _).2 (ciSingle_mem j)) i
  have hqn : ∀ k : ℕ, IntAt P ((q : E) ^ k) := fun k => by
    have h := IntAt.coe P (((q : ℕ) : 𝓞 E) ^ k)
    rwa [map_pow, map_natCast] at h
  have hsplit : ∀ i, g v i = ∑ j : Fin (N - 1), g (Pi.single ⟨j.1, by omega⟩ 1) i * v ⟨j.1, by omega⟩ +
      g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ := fun i => by
    rw [residue_linearEquiv_apply_eq_sum g v i, tlq_sum_split hN]
  have hlastcol : ∀ i : Fin N, i.1 < N - 1 →
      IntAt P (g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ / (q : E)) := fun i hi => by
    have hb := hgB i ⟨N - 1, by omega⟩ (by first | omega | (simp; done) | (simp; omega))
    have e : g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ / (q : E) =
        (q : E) ^ (cc - M - 1) * ((((q : E) ^ cc)⁻¹ * g (Pi.single ⟨N - 1, by omega⟩ 1) i) * ((q : E) ^ M * v ⟨N - 1, by omega⟩)) := by
      have h1 : (q : E) ^ cc = (q : E) ^ (cc - M - 1) * (q : E) ^ M * (q : E) := by
        rw [← pow_add, ← pow_succ, show cc - M - 1 + M + 1 = cc by omega]
      rw [h1]
      field_simp
    rw [e]
    exact (hqn _).mul (hb.mul hvL)
  refine ⟨fun i hi => ?_, ?_⟩
  · have hfirst : IntAt P (∑ j : Fin (N - 1), g (Pi.single ⟨j.1, by omega⟩ 1) i * v ⟨j.1, by omega⟩) :=
      ciIntAt_sum _ _ fun j _ => (hI _ _).mul (hvX _ j.2)
    have hl := hlastcol i hi
    have hlI : IntAt P (g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩) := by
      have e : g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ =
          (q : E) * (g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ / (q : E)) := by field_simp
      rw [e]
      exact (hqn 1 |>.mul hl |> fun h => by simpa using h)
    refine ⟨by rw [hsplit]; exact hfirst.add hlI, ?_⟩
    rw [hsplit, reduction_add hfirst hlI]
    have hz : redP P (g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩) = 0 := by
      have e : g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ =
          (q : E) * (g (Pi.single ⟨N - 1, by omega⟩ 1) i * v ⟨N - 1, by omega⟩ / (q : E)) := by field_simp
      rw [e, reduction_mul (by simpa using hqn 1) hl, redP_natCast_eq_zero hq, zero_mul]
    rw [hz, add_zero, redP_sum _ _ fun j _ => (hI _ _).mul (hvX _ j.2)]
    exact Finset.sum_congr rfl fun j _ => reduction_mul (hI _ _) (hvX _ j.2)
  · rw [hsplit]
    have e : ∑ j : Fin (N - 1), g (Pi.single ⟨j.1, by omega⟩ 1) ⟨N - 1, by omega⟩ * v ⟨j.1, by omega⟩ +
          g (Pi.single ⟨N - 1, by omega⟩ 1) ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ - v ⟨N - 1, by omega⟩ =
        ∑ j : Fin (N - 1), g (Pi.single ⟨j.1, by omega⟩ 1) ⟨N - 1, by omega⟩ * v ⟨j.1, by omega⟩ +
          (g (Pi.single ⟨N - 1, by omega⟩ 1) ⟨N - 1, by omega⟩ - 1) * v ⟨N - 1, by omega⟩ := by ring
    rw [e, mul_add, Finset.mul_sum]
    refine (ciIntAt_sum _ _ fun j _ => ?_).add ?_
    · have hc := hgB ⟨N - 1, by omega⟩ ⟨j.1, by omega⟩ (by first | omega | (simp; done) | (simp; omega))
      have e2 : ((q : E) ^ M)⁻¹ * (g (Pi.single ⟨j.1, by omega⟩ 1) ⟨N - 1, by omega⟩ * v ⟨j.1, by omega⟩) =
          (q : E) ^ (cc - M) * ((((q : E) ^ cc)⁻¹ * g (Pi.single ⟨j.1, by omega⟩ 1) ⟨N - 1, by omega⟩) * v ⟨j.1, by omega⟩) := by
        have h1 : (q : E) ^ cc = (q : E) ^ (cc - M) * (q : E) ^ M := by rw [← pow_add, show cc - M + M = cc by omega]
        rw [h1]
        field_simp
      rw [e2]
      exact (hqn _).mul (hc.mul (hvX _ j.2))
    · have hd := hgD ⟨N - 1, by omega⟩ (by first | omega | (simp; done) | (simp; omega))
      have e2 : ((q : E) ^ M)⁻¹ * ((g (Pi.single ⟨N - 1, by omega⟩ 1) ⟨N - 1, by omega⟩ - 1) * v ⟨N - 1, by omega⟩) =
          (q : E) ^ (cc - 2 * M) * ((((q : E) ^ cc)⁻¹ * (g (Pi.single ⟨N - 1, by omega⟩ 1) ⟨N - 1, by omega⟩ - 1)) *
            ((q : E) ^ M * v ⟨N - 1, by omega⟩)) := by
        have h1 : (q : E) ^ cc = (q : E) ^ (cc - 2 * M) * (q : E) ^ M * (q : E) ^ M := by
          rw [← pow_add, ← pow_add, show cc - 2 * M + M + M = cc by omega]
        rw [h1]
        field_simp
      rw [e2]
      exact (hqn _).mul (hd.mul hvL)
end GlobalTheory
