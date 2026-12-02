-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.windows_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:42.679167+00:00
-- url     : https://prove2.me/submissions/4fbce2f8-1a35-407e-9925-45826d723ea7

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_fd.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_Loss_threshold_prime_le_pow
import Theorems.hex_3d.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_windows_at
import Theorems.hex_ce.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_par_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_32.hex_f8.Thm_Formalism_MainNotions_Lnk_ev_pow_le_exp
import Theorems.hex_72.hex_7d.Thm_Formalism_MainNotions_Lnk_fam_eps_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (C Cb Cord : ℝ) (hCord : 0 ≤ Cord) (δ : ℝ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ e K x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x ∧ 3 ≤ x ∧ ∀ i0 : Fm.Ix x,
      Windows (par Fm x i0 C ((Fm.L x i0).sc.b ^ δ x) Cb Cord) e K ∧
      (Fm.L x i0).sc.p0 (Fm.D x i0).R.k ≤ (Fm.L x i0).sc.X' := by
  have heps : 0 < eps := Lnk.fam_eps_pos Fm
  obtain ⟨a7, h7⟩ := Lnk.ev_pow_le_exp (1 / 2) (eps / 4) 7 (by norm_num) (by positivity)
  have hez : 0 < Fm.ez := div_pos heps (lt_of_lt_of_le one_pos Fm.one_le_J)
  obtain ⟨a2, h2⟩ := Lnk.ev_pow_le_exp 1 (Fm.ez / 5 - Fm.ez / 100) 2 (by norm_num) (by linarith)
  obtain ⟨a36, h36⟩ := Lnk.ev_pow_le_exp 1 (eps / 3) 36 (by norm_num) (by positivity)
  obtain ⟨aδ, hδ'⟩ := Filter.eventually_atTop.mp
    (hδ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max 40 (Fm.Ct + 3), 1 + |C| + |Cb| + Cord,
    max (Fm.x1 + 1) (max 3 (max (Formalism.MainNotions.rG eps : ℝ) (max Fm.Cr (max a7 (max a2 (max a36 aδ)))))), fun x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hx
  obtain ⟨b1, b3, brG, bCr, b7, b2, b36, bδ⟩ := hx
  have hx1 : Fm.x1 < x := by linarith
  have h1x : 1 ≤ x := by linarith
  refine ⟨hx1, b3, fun i0 => ?_⟩
  have hsx := Fm.L_x x i0 hx1
  have hse := Fm.L_eps x i0
  have hx0 : 0 < x := by linarith
  have hS := Fm.sizes x hx1 i0
  constructor
  · rw [pe_par_eq]
    refine pe_windows_at Fm.GK Fm.GK_nonneg Fm.Cr C _ Cb Cord _ hS (by rw [hsx]; exact b3) Fm.one_le_Cr
      (by rw [hsx]; exact bCr) (by rw [hsx]; exact Fm.rho_le x hx1 i0) (by rw [hsx, hse]; exact brG)
      (by rw [hsx, hse]; exact h7 x b7 h1x) (by rw [hsx, Fm.L_ez x i0]; exact h2 x b2 h1x)
      (Real.rpow_nonneg (Real.exp_pos _).le _) ?_ hCord (le_max_left _ _)
      (by rw [Fm.Ct_eq x i0]; exact le_max_right _ _)
    unfold Scale.b Scale.L
    rw [← Real.exp_mul, hsx, hse]
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ x ^ eps := Real.rpow_nonneg hx0.le _
    have := mul_le_mul_of_nonneg_left (hδ' x bδ).le hp
    linarith
  · have h := h36 x b36 h1x
    rw [one_mul] at h
    refine (threshold_prime_le_pow hS.2.2.1).trans ?_
    unfold Scale.X'
    rw [hsx, hse]
    exact h
end Formalism.L2.GlobalTheoryTheory.Loss
