-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.bpLoc1_of_tbb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:28:19.514361+00:00
-- url     : https://prove2.me/submissions/07ccd872-a646-4cf4-8c5c-0c0d58a7ba34

import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Definitions.hex_05.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TopLevelBesselOfHypothesis
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Theorems.hex_55.hex_86.Thm_Formalism_L2_SG_Pf_BesselExpansion_tieTopXk
import Theorems.hex_d3.hex_27.Thm_Formalism_L2_SG_Pf_BesselExpansion_pc_le
import Theorems.hex_09.hex_13.Thm_Formalism_L2_SG_Pf_BesselExpansion_exists_relrep
import Theorems.hex_56.hex_a7.Thm_Formalism_L2_SG_Pf_BesselExpansion_ew_top
import Theorems.hex_1d.hex_cf.Thm_Formalism_L2_SG_Pf_BesselExpansion_theoremB_expansion_bound
import Theorems.hex_f3.hex_1e.Thm_Formalism_L2_SG_Pf_BesselExpansion_weightTie
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_cd.hex_42.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_nonneg_of_rep
import Theorems.hex_72.hex_6f.Thm_Formalism_MainNotions_BigCellDensity_ptG_eq_GPoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.QnWCellW.cN_val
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.BigCellDensity
open scoped InnerProductSpace
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {D : D7} {Ch Cg dist dinf C₄ Cgc : ℝ} {A e : ℕ} (hCg : 2 ≤ Cg) (he : 4 ≤ e) (hC4 : 0 ≤ C₄)
    (hgap : Cgc * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) ≤
      Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) -
        2 * dinf)
    (hW : WeightTie) (hE : EnergyTie) (hCC : CoefCC1 Cgc) (hT : ThmBpTied D Ch Cg dist dinf A C₄) :
    BpLoc1N D Ch Cg dist dinf A (C₄ + 8) e := by
  intro b v L f μsec hok hμN p hGp
  obtain ⟨u, u', pl, n₀, p₀, htie, hA, hbp⟩ := hT b v L f μsec hok hμN
  by_cases h0 : orbSq L f p = 0
  · rw [h0, mul_zero]; exact bot_le
  by_cases hn0 : ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p < 0
  · rw [ENNReal.ofReal_of_nonpos hn0.le, zero_mul]; exact bot_le
  push_neg at hn0
  obtain ⟨g, hrep, hstab⟩ := exists_relrep L f p h0
  have hGpos : 0 < Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p :=
    lt_of_le_of_ne (Formalism.MainNotions.BesselShellMomentBounds.GPoint_nonneg_of_rep L p g hrep) (Ne.symm hGp)
  obtain ⟨hLoc, -, hdinf, hKfin, hsec⟩ := hok
  obtain ⟨hk, -, hc, hκ, hκ', hstd, -, -⟩ := hLoc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlamb, -, -, hall, hgap0, -, -⟩ := hstd
  have hcStd : L.c = cStd := by rw [hc]; simp [cOfDpsi, cStd]
  have hX3 : (8:ℝ) ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := by
    have h2 : (2:ℝ) ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * D.R.rS + 2)
    calc (8:ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
  have hb2 : 2 ≤ b := by
    have hn : 1 < 2 * D.R.rS + D.R.k + 1 := by omega
    have hg := hall ⟨0, by omega⟩ ⟨1, hn⟩ (by simp [Fin.ext_iff])
    have h1 := abs_le.mp (hlamb ⟨0, by omega⟩)
    have h2 := abs_le.mp (hlamb ⟨1, hn⟩)
    have h3 : |lamSH D.R (D.hc v) ⟨0, by omega⟩ - lamSH D.R (D.hc v) ⟨1, hn⟩| ≤ 2 * b :=
      abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    nlinarith [hX3, hCg]
  have hInCC : Formalism.FourierDecayAlt.B.InCC (A0 D.R.k D.R.rS) 1 f := by
    apply hCC D.R.k D.R.rS L f hk hKfin
    intro a a' hne
    have h0' := hgap0 a a' hne
    have ha := abs_le.mp (hdinf a)
    have ha' := abs_le.mp (hdinf a')
    have e1 := le_abs_self (L.lam a - L.lam a')
    have e2 := neg_abs_le (L.lam a - L.lam a')
    have h5 : |lamSH D.R (D.hc v) a - lamSH D.R (D.hc v) a'| ≤ |L.lam a - L.lam a'| + 2 * dinf :=
      abs_le.mpr ⟨by linarith [ha.1, ha.2, ha'.1, ha'.2], by linarith [ha.1, ha.2, ha'.1, ha'.2]⟩
    linarith
  have htie' := htie
  obtain ⟨hz, hz', hπ, hπ', hμW, hμN', hμW'⟩ := htie'
  have horb := tieTopXk D.R.k D.R.rS hk L pl.T.base pl.ν' pl.m₀ hcStd hκ hκ' hz hz' hπ hπ' hμW hμN' hμW'
    pl.hF f p hKfin hInCC hGpos ⟨g, hrep, hstab⟩
  have hTT : Formalism.FourierDecayAlt.TBB.TTp pl = Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z' := by
    unfold Formalism.FourierDecayAlt.TBB.TTp
    rw [hz, hz'] <;> rfl
  have hloc : Formalism.FourierDecayAlt.D.IsLocPt (p.1.map Prod.swap) (D.R.rS + 1) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨(p.2.1 y hy).2, (p.2.1 y hy).1⟩
    · unfold Formalism.FourierDecayAlt.D.ptSize
      rw [List.map_map]
      have hfs : (Prod.fst ∘ Prod.swap : ℂ × ℕ → ℕ) = Prod.snd := rfl
      rw [hfs]
      exact p.2.2
  have hGeq : Formalism.FourierDecayAlt.TBB.Gp pl (p.1.map Prod.swap) = Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p := by
    unfold Formalism.FourierDecayAlt.TBB.Gp
    rw [hTT]
    show Formalism.FourierDecayAlt.D.ptG (Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z') D.R.rS (p.1.map Prod.swap) = _
    exact Formalism.MainNotions.BigCellDensity.ptG_eq_GPoint _ _ p
  have hGp' : 0 < Formalism.FourierDecayAlt.TBB.Gp pl (p.1.map Prod.swap) := by rw [hGeq]; exact hGpos
  have hw := weightTie D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p hk
  have hn : 0 ≤ Formalism.FourierDecayAlt.TBB.nPt D.R.k D.R.rS (Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z')
      (p.1.map Prod.swap) := by rw [← hw]; exact hn0
  have hn' : 0 ≤ Formalism.FourierDecayAlt.TBB.nPt (parOfL L u u').k (parOfL L u u').r (Formalism.FourierDecayAlt.TBB.TTp pl)
      (p.1.map Prod.swap) := by rw [hTT]; exact hn
  have hEw := ew_top pl f (p.1.map Prod.swap) hloc hn'
  have hB := hbp (p.1.map Prod.swap) hloc hGp'
  rw [hGeq] at hB
  have hJ := hE D.R.k D.R.rS L f μsec u u' pl hk hcStd hκ hκ' htie hKfin hInCC hsec
  have hPc : Real.pi ^ (2 * Formalism.MainNotions.BigCellDensity.pc D.R.rS (p.1.map Prod.snd)) ≤
      Real.pi ^ (2 * (2 * D.R.rS + 2) ^ 2) := by
    apply pow_le_pow_right₀ (by linarith [Real.pi_gt_three])
    have h1 := pc_le D.R.rS (p.1.map Prod.snd)
    have h2 : (D.R.rS + 1) ^ 2 ≤ (2 * D.R.rS + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    linarith
  rw [horb, hw]
  rw [hTT] at hEw
  exact theoremB_expansion_bound hb2 he hC4 hGpos hn (by positivity) hPc hA hEw hB hJ
end Formalism.L2.SG.Pf.BesselExpansion
