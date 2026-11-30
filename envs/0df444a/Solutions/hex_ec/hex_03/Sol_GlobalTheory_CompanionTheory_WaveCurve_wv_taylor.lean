-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.wv_taylor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:13:49.667351+00:00
-- url     : https://prove2.me/submissions/7259f6ed-a95f-488c-a6fa-434c003627fd

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_67.hex_71.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_bound
import Theorems.hex_fd.hex_2a.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_hasDerivAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (c : ℝ) {N j : ℕ} (hj : j + 2 ≤ 4 * N) (t h y : ℝ) (hh : |h| ≤ 1) :
    ‖wv c N j (t + h) y - wv c N j t y - (h : ℂ) * wv c N (j + 1) t y‖ ≤
      Real.exp ((|t| + 1) * Real.sqrt (max (c + 1) 0)) * h ^ 2 := by
  set M := Real.exp ((|t| + 1) * Real.sqrt (max (c + 1) 0)) with hM
  have hb : ∀ τ ∈ Set.Icc (t - 1) (t + 1), ‖wv c N (j + 1 + 1) τ y‖ ≤ M := by
    intro τ hτ
    refine (wv_bound c hj τ y).trans (Real.exp_le_exp.2 ?_)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h1 : |τ - t| ≤ 1 := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h2 : |τ| ≤ |t| + |τ - t| := by
      have := abs_add_le t (τ - t)
      simpa using this
    linarith
  have ht : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have h1 : ∀ τ ∈ Set.Icc (t - 1) (t + 1),
      ‖wv c N (j + 1) τ y - wv c N (j + 1) t y‖ ≤ M * |τ - t| := by
    intro τ hτ
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => wv c N (j + 1) τ y) (f' := fun τ => wv c N (j + 1 + 1) τ y)
      (fun x _ => (wv_hasDerivAt c N (j + 1) x y).hasDerivWithinAt) hb (convex_Icc _ _) ht hτ
    simpa [Real.norm_eq_abs] using this
  set A := wv c N (j + 1) t y with hA
  have hψ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => wv c N j τ y - (τ : ℂ) * A)
      (wv c N (j + 1) τ y - A) τ := by
    intro τ
    have h2 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * A) A τ := by
      have := ((hasDerivAt_id τ).ofReal_comp).mul_const A
      simpa using this
    exact (wv_hasDerivAt c N j τ y).sub h2
  have hb2 : ∀ τ ∈ Set.uIcc t (t + h), ‖wv c N (j + 1) τ y - A‖ ≤ M * |h| := by
    intro τ hτ
    have h3 : |τ - t| ≤ |h| := by
      have := Set.abs_sub_left_of_mem_uIcc hτ
      simpa using this
    have h4 : |τ - t| ≤ 1 := h3.trans hh
    have h5 := abs_le.1 h4
    refine (h1 τ ⟨by linarith [h5.1], by linarith [h5.2]⟩).trans ?_
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ : ℝ => wv c N j τ y - (τ : ℂ) * A) (f' := fun τ => wv c N (j + 1) τ y - A)
    (fun x _ => (hψ x).hasDerivWithinAt) hb2 (convex_uIcc _ _)
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have e1 : wv c N j (t + h) y - wv c N j t y - (h : ℂ) * A =
      (wv c N j (t + h) y - ((t + h : ℝ) : ℂ) * A) - (wv c N j t y - (t : ℂ) * A) := by
    push_cast; ring
  rw [e1]
  refine this.trans (le_of_eq ?_)
  have e2 : t + h - t = h := by ring
  rw [e2, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self]
  ring
end GlobalTheory.CompanionTheory.WaveCurve
