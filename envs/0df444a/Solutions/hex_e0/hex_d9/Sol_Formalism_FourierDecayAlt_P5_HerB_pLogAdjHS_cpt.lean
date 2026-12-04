-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.pLogAdjHS_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:30.178184+00:00
-- url     : https://prove2.me/submissions/24e4fc43-720d-46e8-bea8-86ee7b461dcf

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
import Theorems.hex_3a.hex_9b.Thm_Formalism_FourierDecayAlt_P5_HerB_int_hs_of_cpt
import Theorems.hex_40.hex_b3.Thm_Formalism_FourierDecayAlt_P5_HerB_int_dZv_hs
import Theorems.hex_06.hex_0d.Thm_Formalism_FourierDecayAlt_P5_HerB_dZbv_inv_smul
import Theorems.hex_c7.hex_6e.Thm_Formalism_FourierDecayAlt_P5_HerA_hsInner_zero_left
import Theorems.hex_d0.hex_26.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_left
import Theorems.hex_71.hex_d7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_right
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
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_B5_hs_smul_right
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (A Bf : ℂ → (Wq →L[ℂ] Wp)) (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A)
    (hA0 : (0 : ℂ) ∉ tsupport A) (hB : ContDiffOn ℝ 1 Bf {c | c ≠ 0}) :
    ∫ c, B.hsInner (c • dZv A c) (Bf c) / ((‖c‖ ^ 2 : ℝ) : ℂ) =
      -∫ c, B.hsInner (A c) (conj c • dZbv Bf c) / ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  set U : Set ℂ := {c | c ≠ 0} with hUdef
  have hUo : IsOpen U := isOpen_ne
  have hAU : tsupport A ⊆ U := fun x hx h => hA0 (h ▸ hx)
  set G : ℂ → (Wq →L[ℂ] Wp) := fun w => (w⁻¹ : ℂ) • Bf w with hGdef
  have hinv : ContDiffOn ℝ 1 (fun w : ℂ => w⁻¹) U := fun x hx => (contDiffAt_inv ℝ hx).contDiffWithinAt
  have hGc : ContDiffOn ℝ 1 G U := hinv.smul hB
  have hGd : ∀ x ∈ U, DifferentiableAt ℝ G x := fun x hx =>
    (hGc.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  have hBd : ∀ x ∈ U, DifferentiableAt ℝ Bf x := fun x hx =>
    (hB.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  have hGf : ContinuousOn (fderiv ℝ G) U := hGc.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hAd : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hAf : Continuous (fderiv ℝ A) := hA.continuous_fderiv one_ne_zero
  have hDA : ∀ v : ℂ, Continuous (fun x => fderiv ℝ A x v) ∧ HasCompactSupport (fun x => fderiv ℝ A x v) ∧
      tsupport (fun x => fderiv ℝ A x v) ⊆ U := by
    intro v
    have h0 : (fun L : ℂ →L[ℝ] (Wq →L[ℂ] Wp) => L v) 0 = 0 := rfl
    refine ⟨hAf.clm_apply continuous_const,
      HasCompactSupport.comp_left (g := fun L : ℂ →L[ℝ] (Wq →L[ℂ] Wp) => L v) (hAc.fderiv (𝕜 := ℝ)) h0, ?_⟩
    exact ((tsupport_comp_subset (g := fun L : ℂ →L[ℝ] (Wq →L[ℂ] Wp) => L v) h0 (fderiv ℝ A)).trans
      (tsupport_fderiv_subset ℝ (f := A))).trans hAU
  have hGv : ∀ v : ℂ, ContinuousOn (fun x => fderiv ℝ G x v) U := fun v => hGf.clm_apply continuousOn_const
  have e := int_dZv_hs A G (fun x _ => hAd x) (fun x hx => hGd x (hAU hx))
    (int_hs_of_cpt (hDA 1).1 (hDA 1).2.1 (hDA 1).2.2 hGc.continuousOn)
    (int_hs_of_cpt hA.continuous hAc hAU (hGv 1))
    (int_hs_of_cpt (hDA Complex.I).1 (hDA Complex.I).2.1 (hDA Complex.I).2.2 hGc.continuousOn)
    (int_hs_of_cpt hA.continuous hAc hAU (hGv Complex.I))
    (int_hs_of_cpt hA.continuous hAc hAU hGc.continuousOn)
  have hL : (fun c => B.hsInner (c • dZv A c) (Bf c) / ((‖c‖ ^ 2 : ℝ) : ℂ)) =
      fun c => B.hsInner (dZv A c) (G c) := by
    funext c
    by_cases hc : c = 0
    · subst hc
      show B.hsInner ((0 : ℂ) • dZv A 0) (Bf 0) / _ = B.hsInner (dZv A 0) ((0 : ℂ)⁻¹ • Bf 0)
      rw [hs_smul_left, inv_zero, hs_smul_right, map_zero]
      simp
    · have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc
      have hn : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hn, hGdef]
      simp only [hs_smul_left, hs_smul_right, map_inv₀]
      field_simp
  have hR : (fun c => B.hsInner (A c) (conj c • dZbv Bf c) / ((‖c‖ ^ 2 : ℝ) : ℂ)) =
      fun c => B.hsInner (A c) (dZbv G c) := by
    funext c
    by_cases hc : c = 0
    · subst hc
      have : A 0 = 0 := image_eq_zero_of_notMem_tsupport hA0
      simp [this, hsInner_zero_left]
    · have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc
      have hn : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hn, hGdef, dZbv_inv_smul hc (hBd c hc)]
      simp only [hs_smul_right, map_inv₀, Complex.conj_conj]
      field_simp
  rw [hL, hR]
  exact e
end Formalism.FourierDecayAlt.P5.HerB
