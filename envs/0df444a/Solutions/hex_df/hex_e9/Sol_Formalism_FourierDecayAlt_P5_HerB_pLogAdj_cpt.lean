-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.pLogAdj_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:05:15.982463+00:00
-- url     : https://prove2.me/submissions/2e281d68-2e7f-4010-b075-f365a50dc9e2

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Theorems.hex_45.hex_19.Thm_Formalism_FourierDecayAlt_P5_HerB_dZ_conj
import Theorems.hex_db.hex_93.Thm_Formalism_FourierDecayAlt_P5_HerB_dZb_div
import Theorems.hex_aa.hex_74.Thm_Formalism_FourierDecayAlt_P5_HerB_int_dZ_mul
import Theorems.hex_fd.hex_af.Thm_Formalism_FourierDecayAlt_P5_HerB_int_mul_of_cpt
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (f g : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hf0 : (0 : ℂ) ∉ tsupport f)
    (hg : ContDiffOn ℝ 1 g {c | c ≠ 0}) :
    ∫ c, c * NF.dZ f c * conj (g c) / ((‖c‖ ^ 2 : ℝ) : ℂ) =
      -∫ c, f c * conj (conj c * NF.dZb g c) / ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  set U : Set ℂ := {c | c ≠ 0} with hUdef
  have hUo : IsOpen U := isOpen_ne
  have hfU : tsupport f ⊆ U := fun x hx h => hf0 (h ▸ hx)
  set G : ℂ → ℂ := fun w => conj (g w / w) with hGdef
  have hinv : ContDiffOn ℝ 1 (fun w : ℂ => w⁻¹) U := fun x hx => (contDiffAt_inv ℝ hx).contDiffWithinAt
  have hq : ContDiffOn ℝ 1 (fun w => g w / w) U := by
    have := hg.mul hinv
    simpa only [div_eq_mul_inv] using this
  have hGc : ContDiffOn ℝ 1 G U := Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hq
  have hGd : ∀ x ∈ U, DifferentiableAt ℝ G x := fun x hx =>
    (hGc.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  have hgd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  have hqd : ∀ x ∈ U, DifferentiableAt ℝ (fun w => g w / w) x := fun x hx =>
    (hq.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  have hGf : ContinuousOn (fderiv ℝ G) U := hGc.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hff : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hDf : ∀ v : ℂ, Continuous (fun x => fderiv ℝ f x v) ∧ HasCompactSupport (fun x => fderiv ℝ f x v) ∧
      tsupport (fun x => fderiv ℝ f x v) ⊆ U := by
    intro v
    have h0 : (fun L : ℂ →L[ℝ] ℂ => L v) 0 = 0 := rfl
    refine ⟨hff.clm_apply continuous_const,
      HasCompactSupport.comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) (hfc.fderiv (𝕜 := ℝ)) h0, ?_⟩
    exact ((tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℂ => L v) h0 (fderiv ℝ f)).trans
      (tsupport_fderiv_subset ℝ (f := f))).trans hfU
  have hGv : ∀ v : ℂ, ContinuousOn (fun x => fderiv ℝ G x v) U := fun v => hGf.clm_apply continuousOn_const
  have e := int_dZ_mul f G (fun x _ => hfd x) (fun x hx => hGd x (hfU hx))
    (int_mul_of_cpt (hDf 1).1 (hDf 1).2.1 (hDf 1).2.2 hGc.continuousOn)
    (int_mul_of_cpt hf.continuous hfc hfU (hGv 1))
    (int_mul_of_cpt (hDf Complex.I).1 (hDf Complex.I).2.1 (hDf Complex.I).2.2 hGc.continuousOn)
    (int_mul_of_cpt hf.continuous hfc hfU (hGv Complex.I))
    (int_mul_of_cpt hf.continuous hfc hfU hGc.continuousOn)
  have hL : (fun c => c * NF.dZ f c * conj (g c) / ((‖c‖ ^ 2 : ℝ) : ℂ)) = fun c => NF.dZ f c * G c := by
    funext c
    by_cases hc : c = 0
    · subst hc; simp [hGdef]
    · have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc
      have hn : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hn, hGdef]
      simp only [map_div₀]
      field_simp
  have hR : (fun c => f c * conj (conj c * NF.dZb g c) / ((‖c‖ ^ 2 : ℝ) : ℂ)) = fun c => f c * NF.dZ G c := by
    funext c
    by_cases hc : c = 0
    · subst hc
      have : f 0 = 0 := image_eq_zero_of_notMem_tsupport hf0
      simp [this]
    · have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc
      have hn : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hdG : NF.dZ G c = conj (NF.dZb g c) / conj c := by
        rw [hGdef, dZ_conj (hqd c hc), dZb_div hc (hgd c hc), map_div₀]
      rw [hn, hdG, map_mul, Complex.conj_conj]
      field_simp
  rw [hL, hR]
  exact e
end Formalism.FourierDecayAlt.P5.HerB
