-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.exists_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:42:45.127284+00:00
-- url     : https://prove2.me/submissions/1efedb6a-d59a-4521-8ab1-0cb930d2b520

import Mathlib
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
import Theorems.hex_44.hex_dc.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_normSq_line
import Theorems.hex_c2.hex_d6.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_exists_pos
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_08.hex_c0.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_add_left
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_conj
import Theorems.hex_6e.hex_be.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_self_conj
import Theorems.hex_75.hex_fa.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_smul_left
import Theorems.hex_fc.hex_81.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_right
import Theorems.hex_62.hex_52.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_one
import Theorems.hex_f5.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_apply
import Theorems.hex_2f.hex_cf.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_fix
import Theorems.hex_c2.hex_12.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_isIsom
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL
variable {n r k : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
theorem _root_.solution {e : Fin r → Fin n → ℂ} {z z' : Fin n → ℂ} {T T' : ℝ} (hdim : n = 2 * r + 1 + k)
    (hk : 1 ≤ k) (hsig : (Finset.univ.filter (fun i => ε i = false)).card = r + 1) (hez : ∀ a, hJ ε (e a) z = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hT : 0 < T) (hT' : 0 < T') :
    ∃ ρ : Matrix (Fin n) (Fin n) ℂ, UnitaryIsometries.IsIsom ε ρ ∧ (∀ a, ρ *ᵥ e a = e a) ∧
      Complex.normSq (hJ ε z (ρ *ᵥ z')) ≠ T * T' := by
  have hTT : 0 < T * T' := mul_pos hT hT'
  by_cases hγ : hJ ε z z' = 0
  · refine ⟨1, UnitaryIsometries.isIsom_one ε, fun a => one_mulVec _, ?_⟩
    rw [one_mulVec, hγ, map_zero]
    exact hTT.ne
  obtain ⟨p, hpe, hpz, hpp⟩ := exists_pos ε hdim hk hsig hez hzz hT
  set π := (hJ ε p p).re with hπ
  have hpR : hJ ε p p = (π : ℂ) := (Complex.conj_eq_iff_re.1 (UnitaryIsometries.hJ_self_conj ε p)).symm
  set s := Real.sqrt (T / π) with hs
  have hs2 : s * s * π = T := by
    rw [hs, Real.mul_self_sqrt (div_nonneg hT.le hpp.le)]
    field_simp
  set p1 : Fin n → ℂ := (s : ℂ) • p with hp1
  have hp1p1 : hJ ε p1 p1 = T := by
    rw [hp1, UnitaryIsometries.hJ_smul_left, UnitaryIsometries.hJ_smul_right, hpR, Complex.conj_ofReal]
    exact_mod_cast (by rw [← hs2]; ring : s * (s * π) = T)
  have hzp1 : hJ ε z p1 = 0 := by rw [hp1, UnitaryIsometries.hJ_smul_right, hpz, mul_zero]
  have hp1z : hJ ε p1 z = 0 := by rw [UnitaryIsometries.hJ_conj, hzp1, map_zero]
  have hep1 : ∀ a, hJ ε (e a) p1 = 0 := fun a => by rw [hp1, UnitaryIsometries.hJ_smul_right, hpe a, mul_zero]

  obtain ⟨u, huu, heu, hzu, huz'⟩ : ∃ u : Fin n → ℂ, hJ ε u u = 0 ∧ (∀ a, hJ ε (e a) u = 0) ∧
      hJ ε z u = -(T : ℂ) ∧ hJ ε u z' ≠ 0 := by
    have hiso : ∀ t : ℂ, t * conj t = 1 → hJ ε (z + t • p1) (z + t • p1) = 0 := by
      intro t ht
      simp only [UnitaryIsometries.hJ_add_left, UnitaryIsometries.hJ_add_right, UnitaryIsometries.hJ_smul_left, UnitaryIsometries.hJ_smul_right, hzz, hzp1, hp1z,
        hp1p1]
      linear_combination (T : ℂ) * ht
    by_cases hplus : hJ ε (z + (1 : ℂ) • p1) z' ≠ 0
    · refine ⟨z + (1 : ℂ) • p1, hiso 1 (by simp), fun a => ?_, ?_, hplus⟩
      · rw [UnitaryIsometries.hJ_add_right, UnitaryIsometries.hJ_smul_right, hez a, hep1 a]; ring
      · rw [UnitaryIsometries.hJ_add_right, UnitaryIsometries.hJ_smul_right, hzz, hzp1]; ring
    · refine ⟨z + (-1 : ℂ) • p1, hiso (-1) (by simp), fun a => ?_, ?_, ?_⟩
      · rw [UnitaryIsometries.hJ_add_right, UnitaryIsometries.hJ_smul_right, hez a, hep1 a]; ring
      · rw [UnitaryIsometries.hJ_add_right, UnitaryIsometries.hJ_smul_right, hzz, hzp1]; ring
      · push_neg at hplus
        intro hminus
        apply hγ
        rw [UnitaryIsometries.hJ_add_left, UnitaryIsometries.hJ_smul_left] at hplus hminus
        simp only [map_one, map_neg, one_mul, neg_mul] at hplus hminus
        linear_combination (hplus + hminus) / 2
  have hue : ∀ a, hJ ε u (e a) = 0 := fun a => by rw [UnitaryIsometries.hJ_conj, heu a, map_zero]
  set δ : ℂ := Complex.I * hJ ε u z' * T with hδ
  have hδ0 : δ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero huz') (Complex.ofReal_ne_zero.2 hT.ne')
  have hval : ∀ t : ℝ, hJ ε z (UnitaryIsometries.tv ε u (Complex.I * t) *ᵥ z') = hJ ε z z' + (t : ℂ) * δ := by
    intro t
    rw [UnitaryIsometries.tv_apply, UnitaryIsometries.hJ_sub_right, UnitaryIsometries.hJ_smul_right, hzu, hδ]
    ring
  have hsq : ∀ t : ℝ, Complex.normSq (hJ ε z z' + (t : ℂ) * δ) =
      Complex.normSq (hJ ε z z') + t ^ 2 * Complex.normSq δ + 2 * t * (hJ ε z z' * conj δ).re :=
    fun t => normSq_line _ _ t
  have hex : ∃ t : ℝ, Complex.normSq (hJ ε z z' + (t : ℂ) * δ) ≠ T * T' := by
    by_contra hall
    push_neg at hall
    have e0 := hall 0
    have e1 := hall 1
    have e2 := hall 2
    rw [hsq] at e0 e1 e2
    have : Complex.normSq δ = 0 := by nlinarith
    exact hδ0 (Complex.normSq_eq_zero.1 this)
  obtain ⟨t, ht⟩ := hex
  refine ⟨UnitaryIsometries.tv ε u (Complex.I * t), UnitaryIsometries.tv_isIsom ε u ?_, fun a => UnitaryIsometries.tv_fix ε u _ (hue a), ?_⟩
  · rw [huu, mul_zero, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · rw [hval]
    exact ht
end Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
