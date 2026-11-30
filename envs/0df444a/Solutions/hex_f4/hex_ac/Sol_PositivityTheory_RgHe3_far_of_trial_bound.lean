-- Prove2me | solution 1 for PositivityTheory.RgHe3.far_of_trial_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:24:00.460457+00:00
-- url     : https://prove2.me/submissions/1a28b4d5-d944-4f57-9997-f54d2ffdc719

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_32.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FarWeightBounds_LargeParameterSqrtBound
import Theorems.hex_be.hex_1d.Thm_PositivityTheory_RgHe3_FarParameters_large_parameter_sqrt_bound
import Theorems.hex_f0.hex_12.Thm_PositivityTheory_RgHe3_FarParameters_umem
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
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
namespace PositivityTheory.RgHe3
theorem _root_.solution : Trial → Core → Far := by
  intro hT hC n ε ε' e lam d d' g hfit hover hd'
  obtain ⟨C0, hC0, hT'⟩ := hT n ε ε' e lam d d' g hfit hover
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Real.sqrt (2 * C0) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ Real.sqrt_nonneg _
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈C0⌉₊ + 1 := ⟨_, rfl⟩
  have hJC : C0 + 1 ≤ (J : ℝ) := by
    rw [hJ]
    push_cast
    linarith [Nat.le_ceil C0]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((n : ℝ) ^ 3 + 4 * n + 2 + 2 * J) + (4 * (J : ℝ) ^ 2 + 2 * J * n + 2 * J) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * k + 4 * J * k := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨k + J + n, (A + B + 1) ^ 2, ?_⟩
  intro t ht hHC hgap H _ _ _ π hDS
  obtain ⟨hbig, hs1⟩ := FarParameters.large_parameter_sqrt_bound hA0 hB0 ht
  have ht0 : 0 ≤ t := le_trans (sq_nonneg _) ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have ht1 : 1 ≤ t := by nlinarith
  obtain ⟨hU, hDense, x, hx0, hxK, hxq⟩ := hT' t ht1 hHC hgap H π hDS
  have hS0 : 0 < C0 * t := by positivity
  have hsqrt : Real.sqrt (2 * (C0 * t)) = k * Real.sqrt t := by
    rw [hk, ← mul_assoc, Real.sqrt_mul (by positivity) t]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt t := ⟨_, rfl⟩
  rw [← hs] at hbig hs1 hsqrt hsq
  have hks : 0 ≤ k * s := mul_nonneg hk0 (by linarith)
  have hJks : 0 ≤ (J : ℝ) * (k * s) := mul_nonneg hJ0 hks
  have hbig' : A + B * s = ((n : ℝ) ^ 3 + 4 * n + 2 + 2 * J) + 2 * (k * s) +
      ((4 * (J : ℝ) ^ 2 + 2 * J * n + 2 * J) + 4 * (J * (k * s))) := by
    rw [hA, hB]
    ring
  have hP1 : 0 ≤ (n : ℝ) ^ 3 + 4 * n + 2 + 2 * J := by positivity
  have hP2 : 0 ≤ 4 * (J : ℝ) ^ 2 + 2 * J * n + 2 * J := by positivity
  have hcond1 : 2 * (C0 * t) <
      (J : ℝ) * (2 * (t - 2 * (Real.sqrt (2 * (C0 * t)) + J)) - 2 * n - 2) := by
    rw [hsqrt]
    have h1 : (4 * (J : ℝ) ^ 2 + 2 * J * n + 2 * J) + 4 * (J * (k * s)) < t := by linarith
    have h2 : (J : ℝ) * (2 * (t - 2 * (k * s + J)) - 2 * n - 2) =
        2 * J * t - ((4 * (J : ℝ) ^ 2 + 2 * J * n + 2 * J) + 4 * (J * (k * s))) := by ring
    rw [h2]
    have h3 : (2 * C0 + 1) * t ≤ 2 * J * t := by
      apply mul_le_mul_of_nonneg_right _ ht0
      linarith
    nlinarith
  have hcond2 : (n : ℝ) ^ 3 + 4 * n + 2 + 2 * (Real.sqrt (2 * (C0 * t)) + J) ≤ t := by
    rw [hsqrt]
    linarith
  have hτ : ∀ a b : Fin n, a < b → t ≤ (t • d') a - (t • d') b := by
    intro a b hab
    simp only [Pi.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hd' a b hab) ht0
    linarith [mul_sub t (d' a) (d' b)]
  obtain ⟨mu, hmu, hbd, hmap⟩ := hC n ε' H (res e π) hU hDense (t • d') (C0 * t) t J x hS0 hx0 hxK
    (by simpa [mul_assoc] using hxq) hτ hcond1 hcond2
  refine ⟨mu, hmu, ?_, ?_⟩
  · intro a
    have h1 := hbd a
    rw [hsqrt] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [← hs]
    have h2 : (J : ℝ) ≤ J * s := by
      have := mul_le_mul_of_nonneg_left hs1 hJ0
      linarith
    have h3 : (n : ℝ) ≤ n * s := by
      have := mul_le_mul_of_nonneg_left hs1 hn0
      linarith
    have h4 : (k + J + n) * s = k * s + J * s + n * s := by ring
    rw [h4]
    linarith
  · intro H' _ _ _ σ hσ
    obtain ⟨j, hj0, hj⟩ := hmap H' σ hσ
    refine ⟨j, hj0, ?_⟩
    intro h y
    exact hj (um h) (FarParameters.umem h) y
end PositivityTheory.RgHe3
