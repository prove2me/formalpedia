-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.ext_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:40:35.530035+00:00
-- url     : https://prove2.me/submissions/c16e791d-3511-4da9-8aaa-db069d42c885

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Theorems.hex_54.hex_7a.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_isPsh_scale
import Theorems.hex_b8.hex_e9.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_smul_mem_coordDiv_iff
import Theorems.hex_99.hex_35.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_mem_ball_smul_iff
import Theorems.hex_f5.hex_3d.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_mem_closure_off
import Theorems.hex_de.hex_71.Thm_ReciprocityTheory_AnForm_A_pshExtension_thm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (S : Finset (Fin D)) {R : ℝ} (hR : 0 < R) {u : (Fin D → ℂ) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc : ContinuousOn u (ball 0 R \ coordDiv S))
    (hp : IsPsh (ball 0 R \ coordDiv S) u) (hub : ∀ x ∈ ball 0 R \ coordDiv S, u x ≤ B)
    (κ : ℝ) :
    ∃ w : (Fin D → ℂ) → ℝ, w = extT S R u κ ∧ IsPsh (ball 0 R) w ∧
      (∀ x ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, w x = max (u x) (-κ)) ∧
      ∀ x ∈ ball (0 : Fin D → ℂ) R, ∀ δ > 0, ∃ y ∈ ball (0 : Fin D → ℂ) R \ coordDiv S,
        dist y x < δ ∧ w x ≤ max (u y) (-κ) + δ := by
  classical
  set v : (Fin D → ℂ) → ℝ := fun y => u (R • y) with hv
  have hmemR : ∀ y : Fin D → ℂ, R • y ∈ ball (0 : Fin D → ℂ) R \ coordDiv S ↔
      y ∈ ball (0 : Fin D → ℂ) 1 \ coordDiv S := by
    intro y
    rw [Set.mem_diff, Set.mem_diff, mem_ball_smul_iff hR, smul_mem_coordDiv_iff hR.ne']
  have hset : {y : Fin D → ℂ | R • y ∈ ball (0 : Fin D → ℂ) R \ coordDiv S} =
      ball (0 : Fin D → ℂ) 1 \ coordDiv S := by
    ext y
    exact hmemR y
  have hvc : ContinuousOn v (ball (0 : Fin D → ℂ) 1 \ coordDiv S) :=
    hc.comp (continuous_const_smul R).continuousOn fun y hy => (hmemR y).mpr hy
  have hvp : IsPsh (ball (0 : Fin D → ℂ) 1 \ coordDiv S) v := by
    have := isPsh_scale hp R
    rwa [hset] at this
  have hvb : ∀ z ∈ ball (0 : Fin D → ℂ) 1 \ coordDiv S,
      v z ≤ B * Real.log (Real.exp 1 + ∑ i ∈ S, Real.log ‖z i‖⁻¹) := by
    intro z hz
    have h1 : v z ≤ B := hub _ ((hmemR z).mpr hz)
    have hsum : 0 ≤ ∑ i ∈ S, Real.log ‖z i‖⁻¹ := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hzi : z i ≠ 0 := fun h0 => hz.2 ⟨i, hi, h0⟩
      have hlt : ‖z i‖ ≤ 1 := by
        have h3 := norm_le_pi_norm z i
        have h2 : ‖z‖ < 1 := by simpa using hz.1
        linarith
      apply Real.log_nonneg
      rw [one_le_inv₀ (norm_pos_iff.mpr hzi)]
      exact hlt
    have hlog : 1 ≤ Real.log (Real.exp 1 + ∑ i ∈ S, Real.log ‖z i‖⁻¹) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog hB]
  have hext := (pshExtension_thm D S (ball 0 1) v B isOpen_ball subset_rfl hvc hvp hvb).2 κ
  refine ⟨extT S R u κ, rfl, ?_, ?_, ?_⟩
  · have h4 := isPsh_scale hext R⁻¹
    have hset2 : {x : Fin D → ℂ | R⁻¹ • x ∈ ball (0 : Fin D → ℂ) 1} = ball 0 R := by
      ext x
      simp only [Set.mem_setOf_eq]
      rw [← mem_ball_smul_iff hR, smul_inv_smul₀ hR.ne']
    rw [hset2] at h4
    exact h4
  · intro x hx
    have hx' : R⁻¹ • x ∉ coordDiv S := by
      rw [smul_mem_coordDiv_iff (inv_ne_zero hR.ne')]
      exact hx.2
    simp only [extT, limsupExt, if_neg hx', smul_inv_smul₀ hR.ne']
  · intro x hx δ hδ
    by_cases hxA : x ∈ coordDiv S
    · set x' := R⁻¹ • x with hx'
      have hxeq : R • x' = x := by rw [hx', smul_inv_smul₀ hR.ne']
      have hx'A : x' ∈ coordDiv S := (smul_mem_coordDiv_iff (inv_ne_zero hR.ne') x).mpr hxA
      have hx'U : x' ∈ ball (0 : Fin D → ℂ) 1 := by
        rw [← mem_ball_smul_iff hR, hxeq]
        exact hx
      set F : (Fin D → ℂ) → ℝ := fun y => max (u (R • y)) (-κ) with hF
      have hw : extT S R u κ x = limsup F (𝓝[ball (0 : Fin D → ℂ) 1 \ coordDiv S] x') := by
        simp only [extT, limsupExt]
        rw [if_pos ((smul_mem_coordDiv_iff (inv_ne_zero hR.ne') x).mpr hxA)]
      haveI : (𝓝[ball (0 : Fin D → ℂ) 1 \ coordDiv S] x').NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_off S hx'U)
      have hcob : IsCoboundedUnder (· ≤ ·) (𝓝[ball (0 : Fin D → ℂ) 1 \ coordDiv S] x') F :=
        isCoboundedUnder_le_of_le _ (fun y => le_max_right _ _)
      have hfreq := frequently_lt_of_lt_limsup hcob
        (show limsup F (𝓝[ball (0 : Fin D → ℂ) 1 \ coordDiv S] x') - δ <
          limsup F (𝓝[ball (0 : Fin D → ℂ) 1 \ coordDiv S] x') by linarith)
      have hev : ∀ᶠ y in 𝓝[ball (0 : Fin D → ℂ) 1 \ coordDiv S] x',
          y ∈ ball (0 : Fin D → ℂ) 1 \ coordDiv S ∧ dist y x' < δ / R :=
        Filter.Eventually.and eventually_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x' (div_pos hδ hR)))
      obtain ⟨y, hy1, hy2, hy3⟩ := (hfreq.and_eventually hev).exists
      refine ⟨R • y, (hmemR y).mpr hy2, ?_, ?_⟩
      · rw [← hxeq, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]
        calc R * dist y x' < R * (δ / R) := mul_lt_mul_of_pos_left hy3 hR
          _ = δ := by field_simp
      · have hFy : F y = max (u (R • y)) (-κ) := rfl
        rw [hw]
        linarith
    · have hx' : R⁻¹ • x ∉ coordDiv S := by
        rw [smul_mem_coordDiv_iff (inv_ne_zero hR.ne')]
        exact hxA
      have hwx : extT S R u κ x = max (u x) (-κ) := by
        simp only [extT, limsupExt, if_neg hx', smul_inv_smul₀ hR.ne']
      exact ⟨x, ⟨hx, hxA⟩, by simp [hδ], by linarith⟩
end ReciprocityTheory.AnForm.P.RegularChartScaling
