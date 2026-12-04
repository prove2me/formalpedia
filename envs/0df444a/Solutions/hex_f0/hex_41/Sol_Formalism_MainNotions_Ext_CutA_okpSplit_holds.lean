-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.okpSplit_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:39:25.978904+00:00
-- url     : https://prove2.me/submissions/d3226040-0414-4a7e-8b80-6f2f0f86a1c0

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_41.hex_14.Thm_Formalism_MainNotions_Ext_CutA_zc_int
import Theorems.hex_95.hex_bb.Thm_Formalism_MainNotions_Ext_CutA_not_dvd_two
import Theorems.hex_33.hex_7b.Thm_Formalism_MainNotions_Ext_CutA_norm_two_zp
import Theorems.hex_58.hex_92.Thm_Formalism_MainNotions_Ext_CutA_zc_neg
import Theorems.hex_cf.hex_24.Thm_Formalism_MainNotions_Ext_CutA_zc_pow
import Theorems.hex_3a.hex_55.Thm_Formalism_MainNotions_Ext_CutA_norm_int_zp_eq_one
import Theorems.hex_65.hex_25.Thm_Formalism_MainNotions_Ext_CutA_tauKc_sK
import Theorems.hex_01.hex_c6.Thm_Formalism_MainNotions_Ext_CutA_tauK_sK_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution : OkpSplit D := by
  intro p _ lam hp hs
  unfold SplitK at hs
  have hpp : p.Prime := Fact.out
  have hnd : ¬ (p : ℤ) ∣ (D.host.d : ℤ) := by
    intro hdv
    have h0 : ((-(D.host.d : ℤ) : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_neg).2 hdv
    have h1 := (legendreSym.eq_zero_iff p (-(D.host.d : ℤ))).2 h0
    rw [jacobiSym.legendreSym.to_jacobiSym] at h1
    rw [h1] at hs
    exact absurd hs (by decide)
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hs
  push_cast at hr
  set x : ℤ := (r.val : ℤ) with hxdef
  have ex : ((x : ℤ) : ZMod p) = r := by simp [hxdef]
  have hx : (p : ℤ) ∣ x * x + D.host.d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ex]
    linear_combination -hr
  have hnx : ¬ (p : ℤ) ∣ x := by
    intro h
    apply hnd
    have := dvd_sub hx (dvd_mul_of_dvd_left h x)
    simpa using this
  have h2x : ¬ (p : ℤ) ∣ 2 * x := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd h with h | h
    · exact not_dvd_two hp h
    · exact hnx h
  let F : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.C (D.host.d : ℤ)
  have hF : ∀ z : ℤ_[p], F.aeval z = z ^ 2 + (D.host.d : ℤ_[p]) := by intro z; simp [F]
  have hF' : ∀ z : ℤ_[p], (Polynomial.derivative F).aeval z = 2 * z := by
    intro z; simp [F]
    left; exact map_ofNat _ 2
  have hnorm : ‖F.aeval (x : ℤ_[p])‖ < ‖(Polynomial.derivative F).aeval (x : ℤ_[p])‖ ^ 2 := by
    rw [hF, hF']
    have e1 : (x : ℤ_[p]) ^ 2 + (D.host.d : ℤ_[p]) = ((x * x + D.host.d : ℤ) : ℤ_[p]) := by push_cast; ring
    have e2 : 2 * (x : ℤ_[p]) = ((2 * x : ℤ) : ℤ_[p]) := by push_cast; ring
    rw [e1, e2, norm_int_zp_eq_one _ h2x, one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 hx
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  rw [hF] at hz
  have hz2 : z ^ 2 = -((D.host.d : ℤ) : ℤ_[p]) := by push_cast; linear_combination hz
  have hzn : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by
      rw [← norm_pow, hz2, norm_neg, norm_int_zp_eq_one _ hnd]
    rw [← Real.sqrt_sq (norm_nonneg z), h1, Real.sqrt_one]
  have hzc : zc z ^ 2 = tauK D lam (sK D : D.host.K) ^ 2 := by
    rw [← zc_pow, hz2, tauK_sK_sq, zc_neg, zc_int]
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℤ_[p], tauK D lam (sK D : D.host.K) = zc s ∧ ‖s‖ = 1 := by
    have h0 : (tauK D lam (sK D : D.host.K) - zc z) * (tauK D lam (sK D : D.host.K) + zc z) = 0 := by
      linear_combination -hzc
    rcases mul_eq_zero.1 h0 with h | h
    · exact ⟨z, by linear_combination h, hzn⟩
    · exact ⟨-z, by rw [zc_neg]; linear_combination h, by rw [norm_neg, hzn]⟩
  refine ⟨_, subset_closure ⟨sK D, rfl⟩, s, -s, ?_, ?_⟩
  · simp only
    rw [tauKc_sK, hs1, zc_neg]
  · rw [PadicInt.isUnit_iff, sub_neg_eq_add, ← two_mul, norm_mul, norm_two_zp hp, hs2, one_mul]
end Formalism.MainNotions.Ext.CutA
