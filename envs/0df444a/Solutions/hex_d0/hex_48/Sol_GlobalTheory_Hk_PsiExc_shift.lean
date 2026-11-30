-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:34.982228+00:00
-- url     : https://prove2.me/submissions/c29f161e-8cb7-4d07-bb8c-39883ee73a8a

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_53.hex_8d.Thm_GlobalTheory_ExplicitRect_analyticAt_cpow
import Theorems.hex_12.hex_14.Thm_GlobalTheory_ExplicitRect_expand_simple
import Theorems.hex_ad.hex_65.Thm_GlobalTheory_ResRect_residue_rectangle
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.PsiExc
namespace GlobalTheory.Hk.PsiExc
theorem _root_.solution (ψ : ℂ → ℂ) (S : Finset ℂ) (k : ℂ → ℂ) (u σ c T M : ℝ) (hu : 1 < u)
    (hσ : 1 / 2 ≤ σ) (hσc : σ < c) (hc3 : c ≤ 3) (huc : u ^ c ≤ 3 * u) (hT : 0 < T) (hM : 0 ≤ M)
    (hS : ∀ p ∈ S, σ < p.re ∧ p.re < c ∧ p.im = 0)
    (hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ∉ S → DifferentiableAt ℂ ψ s)
    (hp : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p, ψ s = k p / (s - p) + g s)
    (hb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ c → |s.im| ≤ T → (s.re = σ ∨ |s.im| = T) → ‖ψ s‖ ≤ M) :
    ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        -(ψ ((c : ℂ) + t * I)) * (u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))
      + ∑ p ∈ S, k p * ((u : ℂ) ^ p / p)‖ ≤ 18 * (M * u / T) + 4 * (T * M * u ^ σ) := by
  have hu0 : 0 < u := by linarith
  have key := GlobalTheory.ResRect.residue_rectangle
    (fun s => -(ψ s) * (u : ℂ) ^ s / s)
    ⟨σ, -T⟩ ⟨c, T⟩ S (fun p => -(k p * ((u : ℂ) ^ p / p))) hσc (by simp only; linarith)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hS p hp
      simp only [h3]
      exact ⟨h1, h2, by linarith, hT⟩)
    (by
      rintro s ⟨hs, hsS⟩
      simp only [mem_reProdIm, Set.mem_Icc] at hs
      have hs0 : s ≠ 0 := by
        rintro rfl
        have := hs.1.1
        simp only [zero_re] at this
        linarith
      exact (((hd s hs.1.1 hs.1.2 (abs_le.2 hs.2) hsS).neg.mul
        (GlobalTheory.ExplicitRect.analyticAt_cpow hu0 s).differentiableAt).div differentiableAt_id
        hs0).differentiableWithinAt)
    (fun p hpS => by
      obtain ⟨g, hg, hφ⟩ := hp p hpS
      have hp0 : p ≠ 0 := by
        rintro rfl
        have := (hS _ hpS).1
        simp only [zero_re] at this
        linarith
      exact GlobalTheory.ExplicitRect.expand_simple hu0 hp0 hg hφ)
  simp only [Finset.sum_neg_distrib] at key
  have hor : ∀ τ : ℝ, |τ| = T → ‖∫ x : ℝ in σ..c,
      (-(ψ ((x : ℂ) + τ * I)) * (u : ℂ) ^ ((x : ℂ) + τ * I) / ((x : ℂ) + τ * I))‖
      ≤ 9 * (M * u / T) := by
    intro τ hτ
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := c)
      (C := 3 * (M * u / T))
      (f := fun x : ℝ => (-(ψ ((x : ℂ) + τ * I)) * (u : ℂ) ^ ((x : ℂ) + τ * I) / ((x : ℂ) + τ * I)))
      (by
        intro x hx
        rw [Set.uIoc_of_le hσc.le] at hx
        have h1 := hb ((x : ℂ) + τ * I) (by simpa using hx.1.le) (by simpa using hx.2)
          (by simpa using hτ.le) (Or.inr (by simpa using hτ))
        have h2 : ‖(u : ℂ) ^ ((x : ℂ) + τ * I)‖ ≤ 3 * u := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero]
          exact (Real.rpow_le_rpow_of_exponent_le hu.le hx.2).trans huc
        have h3 : T ≤ ‖(x : ℂ) + τ * I‖ := by
          rw [← hτ]
          have := Complex.abs_im_le_norm ((x : ℂ) + τ * I)
          simpa using this
        rw [norm_div, norm_mul, norm_neg]
        calc _ ≤ M * (3 * u) / T := by gcongr
          _ = _ := by ring)
    refine key.trans ?_
    have : |c - σ| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have h4 : 0 ≤ M * u / T := by positivity
    nlinarith
  have left : ‖∫ t : ℝ in (-T)..T,
      (-(ψ ((σ : ℂ) + t * I)) * (u : ℂ) ^ ((σ : ℂ) + t * I) / ((σ : ℂ) + t * I))‖
      ≤ 4 * (T * M * u ^ σ) := by
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
      (C := 2 * (M * u ^ σ))
      (f := fun t : ℝ => (-(ψ ((σ : ℂ) + t * I)) * (u : ℂ) ^ ((σ : ℂ) + t * I) / ((σ : ℂ) + t * I)))
      (by
        intro t ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        have h1 := hb ((σ : ℂ) + t * I) (by simp) (by simpa using hσc.le)
          (by simpa using abs_le.2 ⟨ht.1.le, ht.2⟩) (Or.inl (by simp))
        have h2 : ‖(u : ℂ) ^ ((σ : ℂ) + t * I)‖ = u ^ σ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
          simp
        have h3 : 1 / 2 ≤ ‖(σ : ℂ) + t * I‖ := by
          have := Complex.re_le_norm ((σ : ℂ) + t * I)
          exact hσ.trans (by simpa using this)
        rw [norm_div, norm_mul, norm_neg, h2]
        calc _ ≤ M * u ^ σ / (1 / 2) := by gcongr
          _ = _ := by ring)
    refine key.trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith)]
    ring
  have gen : ∀ a b v l Z : ℂ, a - b + I * v - I * l = 2 * Real.pi * I * (-Z) →
      ‖(1 / (2 * Real.pi) : ℂ) * v + Z‖ ≤ ‖a‖ + ‖b‖ + ‖l‖ := by
    intro a b v l Z e
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e2 : (1 / (2 * Real.pi) : ℂ) * v + Z
        = (1 / (2 * Real.pi) : ℂ) * (I * a - I * b + l) := by
      field_simp
      linear_combination (-I) * e + (v - l + 2 * Real.pi * Z) * I_mul_I
    have n1 : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_one,
        Complex.norm_ofNat, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have n2 : ‖I * a - I * b + l‖ ≤ ‖a‖ + ‖b‖ + ‖l‖ := by
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (I * a) (I * b)
      simp only [norm_mul, norm_I, one_mul] at this
      linarith
    rw [e2, norm_mul]
    have := mul_le_mul n1 n2 (norm_nonneg _) zero_le_one
    linarith
  refine (gen _ _ _ _ _ key).trans ?_
  have a1 := hor (-T) (by rw [abs_neg, abs_of_pos hT])
  have a2 := hor T (abs_of_pos hT)
  linarith
end GlobalTheory.Hk.PsiExc
