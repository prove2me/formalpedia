-- Prove2me | solution 1 for GlobalTheory.LocBaseRel.normsOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:20:22.833852+00:00
-- url     : https://prove2.me/submissions/67989f52-97c0-4283-a958-82bd7298ec2d

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_6b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairRelevantOfPoint
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRationalPointIsPoint
import Definitions.hex_9b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPair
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
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_d7.hex_67.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_neg
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_69.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_neg
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_e7.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_neg
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_20.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_neg
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_6a.hex_47.Thm_Formalism_L2_SG_Pf_LocFacts_lf_cj_mem
import Theorems.hex_dc.hex_e2.Thm_Formalism_L2_SG_Pf_LocFacts_lf_int_of_alg
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_a2.hex_98.Thm_PI_CntNotIntW_iE_mem_O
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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


section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocBaseRel
variable {D : D7}
private theorem exists_Tu_eq_one_add_sq_mul (Z : LocDat D) (p : PlF D) (u : D.what₂.Word) (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L)
    (hg : (Z.M p).split = some g) :
    ∃ w : Valuation.integer (ValuativeRel.valuation (D.s.atP p).Fp), ((Tu D u : ℕ) : (D.s.atP p).Fp) =
      1 + (g.q : (D.s.atP p).Fp) ^ 2 * (w : (D.s.atP p).Fp) := by
  obtain ⟨-, -, -, -, -, hm⟩ := Z.agree p
  cases hs : (D.s.atP p).split with
  | none => simp only [hg, hs] at hm
  | some sg =>
    simp only [hg, hs] at hm
    have hq : (g.q : (D.s.atP p).Fp) = ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) := by
      rw [hm.2]
      exact sg.q_eq
    have hmem := (D.s_split p).mp (by simp [hs])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain ⟨m', hm'⟩ : (Loc.resChar p) ^ 2 ∣
        D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 := by
      rcases hmem with h | h <;> rw [h]
      · exact ⟨D.host.QS * D.host.q * D.host.d * D.host.g 1 ^ 2, by ring⟩
      · exact ⟨D.host.QS * D.host.q * D.host.d * D.host.g 0 ^ 2, by ring⟩
    obtain ⟨π, -, hπ, hπ1⟩ := D.T_norm u
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hπ1
    rw [hm'] at hx
    have hxE := congrArg (algebraMap (𝓞 D.host.E) D.host.E) hx
    simp only [map_mul, map_sub, map_one, map_natCast, ← RingOfIntegers.coe_eq_algebraMap] at hxE
    push_cast at hxE
    have hιπ : (D.s.atP p).ιE (π : D.host.E) = 1 + ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) ^ 2 *
        ((m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E)) := by
      have h := congrArg (D.s.atP p).ιE hxE
      simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at h
      linear_combination -h
    have hιπc : (D.s.atP p).ιE (D.host.conj (π : D.host.E)) = 1 + ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) ^ 2 *
        ((m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E))) := by
      rw [← D.conjF_eq, ← (D.s.atP p).cj_ιE, hιπ]
      simp only [map_add, map_one, map_mul, map_pow, map_natCast]
    have hXO : (D.s.atP p).ιE (x : D.host.E) ∈ (D.s.atP p).O := PI.CntNotIntW.iE_mem_O D p x
    have hXcO : (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E)) ∈ (D.s.atP p).O :=
      Formalism.L2.SG.Pf.LocFacts.lf_cj_mem p _ hXO
    have hYO : (m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E) +
        (m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E)) +
        ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) ^ 2 * ((m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E)) *
          ((m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E))) ∈ (D.s.atP p).O :=
      add_mem (add_mem (mul_mem (natCast_mem _ _) hXO) (mul_mem (natCast_mem _ _) hXcO))
        (mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (mul_mem (natCast_mem _ _) hXO))
          (mul_mem (natCast_mem _ _) hXcO))
    have hT : ((Tu D u : ℕ) : (D.s.atP p).Ep) = 1 + ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) ^ 2 *
        ((m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E) +
        (m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E)) +
        ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) ^ 2 * ((m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E)) *
          ((m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E)))) := by
      have hTE : ((Tu D u : ℕ) : D.host.E) = (π : D.host.E) * D.host.conj (π : D.host.E) := hπ.symm
      have h := congrArg (D.s.atP p).ιE hTE
      rw [map_natCast, map_mul, hιπ, hιπc] at h
      rw [h]
      ring
    have hc0 := (D.s.atP p).char0
    have hℓ0 : ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ≠ 0 :=
      Nat.cast_ne_zero.mpr (D.s.atP p).ellPrime.out.ne_zero
    have hℓ2 : ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ^ 2 ≠ 0 := pow_ne_zero 2 hℓ0
    have hw0 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep
        ((((Tu D u : ℕ) : (D.s.atP p).Fp) - 1) / ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ^ 2) ∈
        (D.s.atP p).O := by
      have hu : IsUnit (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ^ 2)) :=
        (isUnit_iff_ne_zero.mpr hℓ2).map _
      have he : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep
          ((((Tu D u : ℕ) : (D.s.atP p).Fp) - 1) / ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ^ 2) =
          (m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E) +
          (m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E)) +
          ((Loc.resChar p : ℕ) : (D.s.atP p).Ep) ^ 2 * ((m' : (D.s.atP p).Ep) * (D.s.atP p).ιE (x : D.host.E)) *
            ((m' : (D.s.atP p).Ep) * (D.s.atP p).cj ((D.s.atP p).ιE (x : D.host.E))) := by
        apply hu.mul_left_cancel
        rw [← map_mul, mul_div_cancel₀ _ hℓ2, map_sub, map_natCast, map_one, map_pow, map_natCast, hT]
        ring
      rw [he]
      exact hYO
    refine ⟨⟨_, Formalism.L2.SG.Pf.LocFacts.lf_int_of_alg p _ hw0⟩, ?_⟩
    rw [hq]
    field_simp
    ring
end GlobalTheory.LocBaseRel
namespace GlobalTheory.LocBaseRel
open ValuativeRel
variable {D : D7}
end GlobalTheory.LocBaseRel
namespace GlobalTheory.LocBaseRel
variable {D : D7}
end GlobalTheory.LocBaseRel
end
end

set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocBaseRel
open ValuativeRel
variable {D : D7}
namespace GlobalTheory.LocBaseRel
theorem _root_.solution (Z : LocDat D) (p : PlF D) (u u' : D.what₂.Word) (P : Formalism.MainNotions.S.LocNG.FPair (locH Z p) D.R.rS) :
    P.A.T = ((Tu D u : ℕ) : (D.s.atP p).Fp) → P.B.T = ((Tu D u' : ℕ) : (D.s.atP p).Fp) → P.NormsOK := by
  intro hA hB
  have hc0 := (D.s.atP p).char0
  have hn : Tu D u ≠ 0 := (D.mem u).A.T_prime.ne_zero
  have hn' : Tu D u' ≠ 0 := (D.mem u').A.T_prime.ne_zero
  have hU : ∀ (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L) (w : 𝒪[(D.s.atP p).Fp]), IsUnit (1 + g.q ^ 2 * w) := by
    intro g w
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-(g.q ^ 2 * w)) with h | h
    · have h2 : IsUnit (g.q ^ 2 * w) := by simpa using h.neg
      exact absurd ((isUnit_pow_iff two_ne_zero).mp (isUnit_of_mul_isUnit_left h2)) g.q_irr.not_isUnit
    · simpa [sub_neg_eq_add] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]
    exact natCast_mem _ _
  · rw [hA]
    exact_mod_cast hn
  · rw [hB]
    exact natCast_mem _ _
  · rw [hB]
    exact_mod_cast hn'
  · intro g hg
    obtain ⟨w, hw⟩ := exists_Tu_eq_one_add_sq_mul Z p u g hg
    obtain ⟨w', hw'⟩ := exists_Tu_eq_one_add_sq_mul Z p u' g hg
    refine ⟨?_, w - w', ?_⟩
    · obtain ⟨U, hU1⟩ := hU g w
      obtain ⟨U', hU1'⟩ := hU g w'
      refine ⟨((U⁻¹ : (𝒪[(D.s.atP p).Fp])ˣ) : 𝒪[(D.s.atP p).Fp]),
        ((U'⁻¹ : (𝒪[(D.s.atP p).Fp])ˣ) : 𝒪[(D.s.atP p).Fp]), ?_, ?_⟩
      · have h1 := congrArg Subtype.val U.inv_mul
        rw [hU1] at h1
        rw [hA, hw]
        simpa using h1
      · have h1 := congrArg Subtype.val U'.inv_mul
        rw [hU1'] at h1
        rw [hB, hw']
        simpa using h1
    · rw [hA, hB, hw, hw']
      push_cast
      ring
end GlobalTheory.LocBaseRel
