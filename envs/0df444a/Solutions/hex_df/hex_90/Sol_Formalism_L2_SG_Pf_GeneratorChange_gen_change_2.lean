-- Prove2me | solution 2 for Formalism.L2.SG.Pf.GeneratorChange.gen_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:11.02765+00:00
-- url     : https://prove2.me/submissions/12d5eb84-d1e5-47d3-9af9-5b35863df765

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_90.hex_58.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_comb
import Theorems.hex_2a.hex_bd.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_one
import Theorems.hex_3c.hex_be.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_mem_spanO
import Theorems.hex_d5.hex_44.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_mem_spanE
import Theorems.hex_89.hex_ba.Thm_Formalism_L2_SG_Pf_GeneratorChange_spanE_comb_le
import Theorems.hex_de.hex_04.Thm_Formalism_L2_SG_Pf_GeneratorChange_linInd_comb
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_add
import Theorems.hex_10.hex_3e.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_smul
import Theorems.hex_4a.hex_23.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_sub_mat
import Theorems.hex_c8.hex_3f.Thm_Formalism_L2_SG_Pf_GeneratorChange_prim_comb
import Theorems.hex_44.hex_79.Thm_Formalism_L2_SG_Pf_GeneratorChange_frame_comb
import Theorems.hex_26.hex_61.Thm_Formalism_L2_SG_Pf_GeneratorChange_dl_comb
import Theorems.hex_a5.hex_6a.Thm_Formalism_L2_SG_Pf_GeneratorChange_smulLat_mem
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
attribute [local simp] PI.NRL.coe_cj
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
set_option maxHeartbeats 2000000
namespace Formalism.L2.SG.Pf.GeneratorChange
theorem _root_.solution (t : Term V M r) (C Ci : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hC0 : ∀ a b, b < a → C a b = 0)
    (hC1 : ∀ a, C a a = 1) (hCO : ∀ a b, C a b ∈ M.L.O) (hCiO : ∀ a b, Ci a b ∈ M.L.O) (hCCi : C * Ci = 1)
    (hCiC : Ci * C = 1) (hAdm : ∀ g, M.split = some g → H.Admissible g (chg t (comb C t.f')))
    (hgen : H.IsGeneric t) : H.IsGeneric (chg t (comb C t.f')) := by
  obtain ⟨⟨hSD, hF, hF', hD1, hG, hmodeG⟩, hMM⟩ := hgen
  have hDl : ∀ l, H.Dl t.f (comb C t.f') l = H.Dl t.f t.f' l := dl_comb H t.f t.f' C hC0 hC1
  refine ⟨⟨hSD, hF, frame_comb H t.abelian₂ t.f' t.T' C Ci hC0 hC1 hCO hCiO hCCi hCiC hF', ?_, ?_, ?_⟩, ?_⟩
  · show IsUnit (H.Dl t.f (comb C t.f') (r + 1)); rw [hDl]; exact hD1
  · show H.Gdet t.f (comb C t.f') t.T t.T' ≠ 0
    unfold HermSp.Gdet; rw [hDl, hDl]; exact hG
  · intro g hg
    obtain ⟨h1, h2, -⟩ := hmodeG g hg
    exact ⟨h1, h2, hAdm g hg⟩
  · rcases hM : M.split with _ | g
    ·
      have hMM' : H.Prim t.abelian₂ (Sum.elim t.f t.f') := by simpa only [HermSp.MMfam, hM] using hMM
      show H.Prim t.abelian₂ (H.MMfam (chg t (comb C t.f')))
      simp only [HermSp.MMfam, hM]
      have e : (Sum.elim t.f (comb C t.f') : Fin (r + 1) ⊕ Fin (r + 1) → V) =
          comb (Matrix.fromBlocks 1 0 0 C) (Sum.elim t.f t.f') := by
        funext k
        rcases k with a | b
        · simp [comb, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]
        · simp [comb, Matrix.fromBlocks, Fintype.sum_sum_type]
      show H.Prim t.abelian₂ (Sum.elim t.f (comb C t.f'))
      rw [e]
      refine prim_comb H _ _ _ (Matrix.fromBlocks 1 0 0 Ci) ?_ ?_ ?_ ?_ hMM'
      · rintro (i | i) (k | k) <;> simp [Matrix.fromBlocks, Matrix.one_apply] <;> first | (split_ifs <;> simp) | exact hCO _ _
      · rintro (i | i) (k | k) <;> simp [Matrix.fromBlocks, Matrix.one_apply] <;> first | (split_ifs <;> simp) | exact hCiO _ _
      · rw [Matrix.fromBlocks_multiply]; simp [hCCi, Matrix.fromBlocks_one]
      · rw [Matrix.fromBlocks_multiply]; simp [hCiC, Matrix.fromBlocks_one]
    ·
      set κ : E := algebraMap F E ((g.q : F)⁻¹) with hκdef
      set κ' : E := algebraMap F E (g.q : F) with hκ'def
      have hq0 : (g.q : F) ≠ 0 := fun h => g.q_irr.ne_zero (Subtype.ext h)
      have hκκ' : κ * κ' = 1 := by rw [hκdef, hκ'def, ← map_mul, inv_mul_cancel₀ hq0, map_one]
      have hMM' : H.Prim t.abelian₂ (Sum.elim t.f (fun a => κ • (t.f' a - t.f a))) := by
        simpa only [HermSp.MMfam, hM] using hMM
      simp only [HermSp.MMfam, hM]
      show H.Prim t.abelian₂ (Sum.elim t.f (fun a => κ • (comb C t.f' a - t.f a)))
      set m : Fin (r + 1) → V := fun a => κ • (t.f' a - t.f a) with hmdef
      set m'' : Fin (r + 1) → V := fun a => κ • (comb C t.f' a - t.f a) with hm''def
      have hsub : ∀ (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v w : Fin (r + 1) → V),
          comb A (v - w) = comb A v - comb A w := by
        intro A v w; funext k; simp only [comb, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      have hrel : m'' = comb C m + κ • comb (C - 1) t.f := by
        have e1 : m = κ • (t.f' - t.f) := rfl
        have e2 : m'' = κ • (comb C t.f' - t.f) := rfl
        rw [e1, e2, comb_smul, hsub, comb_sub_mat, comb_one, ← smul_add]
        congr 1
        abel
      have hciM : comb Ci m'' = m + κ • comb (1 - Ci) t.f := by
        rw [hrel, comb_add, comb_comb, hCCi, comb_one, comb_smul, comb_comb, Matrix.sub_mul, hCCi, Matrix.one_mul]
      have hm''L : ∀ b, m'' b ∈ t.abelian₂ := by
        intro b
        obtain ⟨y, hy, hxy⟩ := smulLat_mem H (hAdm g hM b)
        have e : m'' b = y := by
          show κ • (comb C t.f' b - t.f b) = y
          have : comb C t.f' b - t.f b = κ' • y := hxy
          rw [this, smul_smul, hκκ', one_smul]
        rw [e]; exact hy
      set v : Fin (r + 1) ⊕ Fin (r + 1) → V := Sum.elim t.f m with hvdef
      set w : Fin (r + 1) ⊕ Fin (r + 1) → V := Sum.elim t.f m'' with hwdef
      set A : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E :=
        Matrix.fromBlocks 1 (κ • (C - 1)) 0 C with hAdef
      set B' : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E :=
        Matrix.fromBlocks 1 (-(κ • (C - 1)) * Ci) 0 Ci with hB'def
      have hB'A : B' * A = 1 := by
        rw [hB'def, hAdef, Matrix.fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          hCiC, Matrix.mul_assoc, Matrix.neg_mul, neg_add_cancel]
        rw [add_neg_cancel, Matrix.fromBlocks_one]
      have hwA : w = comb A v := by
        funext k
        rcases k with a | b
        · simp [hwdef, hvdef, hAdef, comb, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]
        · have h1 := congrFun hrel b
          simp only [hwdef, hvdef, hAdef, comb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂] at h1 ⊢
          rw [h1]
          simp only [comb, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul, Pi.add_apply, Pi.smul_apply]
          abel
      rw [hwA]
      refine ⟨fun k => ?_, linInd_comb A B' hB'A v hMM'.2.1, fun x hx hxE => ?_⟩
      · rw [← hwA]
        rcases k with a | b
        · exact hF.1.1 a
        · exact hm''L b
      · have hx' : x ∈ Submodule.span E (Set.range v) := spanE_comb_le A v hxE
        have hxO := hMM'.2.2 x hx hx'
        rw [← hwA]
        refine (Submodule.span_le.2 ?_) hxO
        rintro _ ⟨k, rfl⟩
        rcases k with i | j
        · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        · have hrw : Set.range m'' ⊆ Set.range w := by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inr b, rfl⟩
          have hrf : Set.range t.f ⊆ Set.range w := by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩
          have hc : comb Ci m'' j ∈ Submodule.span M.L.O (Set.range w) :=
            Submodule.span_mono hrw (comb_mem_spanO Ci hCiO m'' j)
          have hcL : comb Ci m'' j ∈ t.abelian₂ :=
            (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact hm''L b)) (comb_mem_spanO Ci hCiO m'' j)
          have hyL : (κ • comb (1 - Ci) t.f) j ∈ t.abelian₂ := by
            have e : (κ • comb (1 - Ci) t.f) j = comb Ci m'' j - m j := by
              rw [hciM, Pi.add_apply]; abel
            rw [e]; exact sub_mem hcL (hMM'.1 (Sum.inr j))
          have hyE : (κ • comb (1 - Ci) t.f) j ∈ Submodule.span E (Set.range t.f) :=
            Submodule.smul_mem _ _ (comb_mem_spanE _ t.f j)
          have hyO := Submodule.span_mono hrf (hF.1.2.2 _ hyL hyE)
          have e : v (Sum.inr j) = comb Ci m'' j - (κ • comb (1 - Ci) t.f) j := by
            show m j = _
            rw [hciM, Pi.add_apply]; abel
          rw [e]
          exact sub_mem hc hyO
end Formalism.L2.SG.Pf.GeneratorChange
