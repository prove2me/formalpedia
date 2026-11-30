-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OdeRoots.Above.young_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:58:00.130407+00:00
-- url     : https://prove2.me/submissions/20710b92-4573-4021-bb02-66ec3ca58246

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_e3.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecond
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0b.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qh27_smooth_on_group_sum__6121d826b00c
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open MeasureTheory Set Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OdeRoots GlobalTheory.CompanionTheory.OdeRoots.Above
namespace GlobalTheory.CompanionTheory.OdeRoots.Above
theorem _root_.solution (a C : ℝ) (ha : 0 < a) (x : ℝ → ℝ) (hx : Continuous x) (t T : ℝ) (hT : t ≤ T)
    (hC : ∫ r in t..T, x r ^ 2 ≤ C) :
    ∫ r in t..T, Real.exp (-a * r) * x r ≤ Real.exp (-a * t) * (C / 2 + 1 / (4 * a)) := by
  let B : ℝ → ℝ := fun r => -(Real.exp (a * t) * Real.exp (-2 * a * r)) / (4 * a)
  let B' : ℝ → ℝ := fun r => Real.exp (a * t) * Real.exp (-2 * a * r) / 2
  have hB' : Continuous B' := by fun_prop
  have hBd : ∀ r, HasDerivAt B (B' r) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-2 * a * r))
        (Real.exp (-2 * a * r) * (-2 * a)) r := by
      simpa using ((hasDerivAt_id r).const_mul (-2 * a)).exp
    have h2 := ((h1.const_mul (Real.exp (a * t))).neg).div_const (4 * a)
    refine h2.congr_deriv ?_
    simp only [B']
    field_simp
    ring
  have hI : ∫ r in t..T, B' r = B T - B t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hBd r)
      (hB'.intervalIntegrable _ _)
  have hpt : ∀ r, Real.exp (-a * r) * x r ≤ (Real.exp (-a * t) / 2) * x r ^ 2 + B' r := by
    intro r
    obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-a * t) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Real.exp (a * t) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (-a * r) := ⟨_, rfl⟩
    have huv : u * v = 1 := by
      rw [hu, hv, ← Real.exp_add]
      simp
    have hv0 : 0 < v := hv ▸ Real.exp_pos _
    have hw2 : Real.exp (-2 * a * r) = w ^ 2 := by
      rw [hw, sq, ← Real.exp_add]
      congr 1
      ring
    simp only [B']
    rw [hw2, ← hu, ← hv, ← hw]
    have h0 : 0 ≤ v * (u * x r - w) ^ 2 / 2 := by positivity
    have h1 : v * (u * x r - w) ^ 2 / 2 =
        (u * v) * u * x r ^ 2 / 2 - (u * v) * (x r * w) + v * w ^ 2 / 2 := by ring
    rw [h1, huv] at h0
    nlinarith
  have hmono : ∫ r in t..T, Real.exp (-a * r) * x r ≤
      ∫ r in t..T, ((Real.exp (-a * t) / 2) * x r ^ 2 + B' r) :=
    intervalIntegral.integral_mono_on hT (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) (fun r _ => hpt r)
  have hsplit : ∫ r in t..T, ((Real.exp (-a * t) / 2) * x r ^ 2 + B' r) =
      (Real.exp (-a * t) / 2) * (∫ r in t..T, x r ^ 2) + (B T - B t) := by
    have c1 : IntervalIntegrable (fun r => (Real.exp (-a * t) / 2) * x r ^ 2) volume t T := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_add c1 (hB'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hI]
  have hBT : B T ≤ 0 := by
    simp only [B]
    have : 0 ≤ Real.exp (a * t) * Real.exp (-2 * a * T) / (4 * a) := by positivity
    rw [neg_div]
    linarith
  have hBt : -B t = Real.exp (-a * t) * (1 / (4 * a)) := by
    simp only [B]
    have e : Real.exp (a * t) * Real.exp (-2 * a * t) = Real.exp (-a * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hCe : (Real.exp (-a * t) / 2) * (∫ r in t..T, x r ^ 2) ≤ (Real.exp (-a * t) / 2) * C :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  rw [hsplit] at hmono
  nlinarith
end GlobalTheory.CompanionTheory.OdeRoots.Above
