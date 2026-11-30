-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_differentiableOn_wd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:50:19.186028+00:00
-- url     : https://prove2.me/submissions/3ff3aa2a-e940-4888-8af1-2335e6651382

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_aa.hex_fc.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_wd_eq_fderiv
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
private lemma deriv_comp_line_zero_eq_fderiv {n : ℕ} (h : V n → ℂ) (x w : V n) (hd : DifferentiableAt ℂ h x) :
    deriv (fun t : ℂ => h (x + t • w)) 0 = fderiv ℂ h x w := by
  have h1 : HasDerivAt (fun t : ℂ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add x
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)).deriv
private lemma norm_fderiv_apply_le_of_bound_on_closedBall {n : ℕ} (h : V n → ℂ) (U : Set (V n)) (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) (y : V n) (R M : ℝ) (hR : 0 < R)
    (hsub : closedBall y (6 * R) ⊆ U) (hM : ∀ x ∈ closedBall y (6 * R), ‖h x‖ ≤ M) :
    ∀ x ∈ closedBall y (5 * R), ∀ w : V n, ‖fderiv ℂ h x w‖ ≤ M / R * ‖w‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM y (mem_closedBall_self (by positivity)))
  have hmaps : ∀ x ∈ closedBall y (5 * R), ∀ w : V n, ‖w‖ ≤ 1 → ∀ t ∈ closedBall (0 : ℂ) R,
      x + t • w ∈ closedBall y (6 * R) := by
    intro x hx w hw t ht
    rw [mem_closedBall] at hx ht ⊢
    rw [dist_zero_right] at ht
    have h1 : ‖t • w‖ ≤ R := by
      rw [norm_smul]
      nlinarith [norm_nonneg t, norm_nonneg w]
    calc dist (x + t • w) y ≤ dist x y + ‖t • w‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ 6 * R := by linarith
  have hest1 : ∀ x ∈ closedBall y (5 * R), ∀ w : V n, ‖w‖ ≤ 1 → ‖fderiv ℂ h x w‖ ≤ M / R := by
    intro x hx w hw
    have hxU : x ∈ U := hsub (closedBall_subset_closedBall (by linarith) hx)
    rw [← deriv_comp_line_zero_eq_fderiv h x w (hh.differentiableAt (hU.mem_nhds hxU))]
    have hfd : DifferentiableOn ℂ (fun t : ℂ => h (x + t • w)) (closedBall 0 R) := by
      intro t ht
      have hd : DifferentiableAt ℂ h (x + t • w) :=
        hh.differentiableAt (hU.mem_nhds (hsub (hmaps x hx w hw t ht)))
      exact (hd.comp t ((differentiableAt_const x).add
        (differentiableAt_id.smul_const w))).differentiableWithinAt
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hfd.diffContOnCl_ball subset_rfl)
    intro t ht
    exact hM _ (hmaps x hx w hw t (sphere_subset_closedBall ht))
  intro x hx w
  by_cases hw : w = 0
  · rw [hw, map_zero, norm_zero, norm_zero, mul_zero]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  set u : V n := ((‖w‖ : ℝ) : ℂ)⁻¹ • w with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos,
      inv_mul_cancel₀ hwpos.ne']
  have hwu : fderiv ℂ h x w = ((‖w‖ : ℝ) : ℂ) * fderiv ℂ h x u := by
    rw [hu, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hwne, one_mul]
  have h1 := hest1 x hx u hun.le
  rw [hwu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos]
  nlinarith
private lemma norm_sub_translate_le_of_fderiv_bound {n : ℕ} (h : V n → ℂ) (U : Set (V n)) (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) (y : V n) (R M : ℝ) (hR : 0 < R)
    (hsub : closedBall y (5 * R) ⊆ U)
    (hest : ∀ x ∈ closedBall y (5 * R), ∀ w : V n, ‖fderiv ℂ h x w‖ ≤ M / R * ‖w‖)
    (pv : V n) (hpvn : ‖pv‖ ≤ R) :
    ∀ a ∈ ball y R, ∀ b ∈ ball y R, ‖h (a + pv) - h (b + pv)‖ ≤ M / R * ‖a - b‖ := by
  intro a ha b hb
  have hpt : ∀ s ∈ closedBall (0 : ℂ) 1, b + s • (a - b) + pv ∈ closedBall y (5 * R) := by
    intro s hs
    rw [mem_closedBall, dist_zero_right] at hs
    rw [mem_ball] at ha hb
    rw [mem_closedBall]
    have hab : ‖a - b‖ ≤ 2 * R := by
      calc ‖a - b‖ = ‖(a - y) - (b - y)‖ := by congr 1; abel
        _ ≤ ‖a - y‖ + ‖b - y‖ := norm_sub_le _ _
        _ ≤ 2 * R := by rw [← dist_eq_norm, ← dist_eq_norm]; linarith
    have hs2 : ‖s • (a - b)‖ ≤ 2 * R := by
      rw [norm_smul]
      nlinarith [norm_nonneg s, norm_nonneg (a - b)]
    calc dist (b + s • (a - b) + pv) y = ‖(b - y) + s • (a - b) + pv‖ := by
          rw [dist_eq_norm]
          congr 1
          abel
      _ ≤ ‖b - y‖ + ‖s • (a - b)‖ + ‖pv‖ := norm_add₃_le
      _ ≤ 5 * R := by rw [← dist_eq_norm]; linarith
  have hdv : ∀ s ∈ closedBall (0 : ℂ) 1, HasDerivAt (fun s : ℂ => h (b + s • (a - b) + pv))
      (fderiv ℂ h (b + s • (a - b) + pv) (a - b)) s := by
    intro s hs
    have hd := (hh.differentiableAt (hU.mem_nhds (hsub (hpt s hs)))).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℂ => b + s • (a - b) + pv) (a - b) s := by
      simpa using (((hasDerivAt_id s).smul_const (a - b)).const_add b).add_const pv
    exact hd.comp_hasDerivAt s h1
  have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℂ => h (b + s • (a - b) + pv)) (C := M / R * ‖a - b‖) (x := 0) (y := 1)
    (fun s hs => (hdv s hs).differentiableAt)
    (fun s hs => by rw [(hdv s hs).deriv]; exact hest _ (hpt s hs) _)
    (mem_closedBall_self zero_le_one) (by simp)
  simpa using hmvt
end
end ReciprocityTheory.L2DbarEstimates.I
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {n : ℕ} (j : Fin n) (h : V n → ℂ) (U : Set (V n)) (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (wd n j h) U := by
  classical
  set v : V n := bas n j with hvdef
  have hvn : ‖v‖ = 1 := by
    rw [hvdef]
    unfold bas
    rw [EuclideanSpace.norm_single, norm_one]
  have hwd_eq : ∀ y ∈ U, wd n j h y = fderiv ℂ h y v :=
    fun y hy => fx_wd_eq_fderiv j h y (hh.differentiableAt (hU.mem_nhds hy))
  suffices H : ∀ y ∈ U, DifferentiableAt ℂ (fun y' => fderiv ℂ h y' v) y by
    intro y hy
    refine ((H y hy).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact hwd_eq y' hy'
  intro y hy
  obtain ⟨R0, hR0, hball⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨R, hR, hRdef⟩ : ∃ R : ℝ, 0 < R ∧ R = R0 / 8 := ⟨R0 / 8, by positivity, rfl⟩
  have hR0' : 0 ≤ R := hR.le
  have hsub : closedBall y (6 * R) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hsub5 : closedBall y (5 * R) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall y (6 * R)).exists_bound_of_continuousOn
    (hh.continuousOn.mono hsub)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM y (mem_closedBall_self (by positivity)))
  have hest := norm_fderiv_apply_le_of_bound_on_closedBall h U hU hh y R M hR hsub hM
  have hin : ∀ y' ∈ ball y R, ∀ θ : ℝ, y' + circleMap 0 R θ • v ∈ closedBall y (5 * R) := by
    intro y' hy' θ
    rw [mem_ball] at hy'
    rw [mem_closedBall]
    have h1 : ‖circleMap 0 R θ • v‖ = R := by
      rw [norm_smul, norm_circleMap_zero, hvn, mul_one, abs_of_pos hR]
    calc dist (y' + circleMap 0 R θ • v) y ≤ dist y' y + ‖circleMap 0 R θ • v‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ 5 * R := by linarith
  have hpvn : ∀ θ : ℝ, ‖circleMap 0 R θ • v‖ ≤ R := fun θ => by
    rw [norm_smul, norm_circleMap_zero, hvn, mul_one, abs_of_pos hR]
  have hne : ∀ θ : ℝ, circleMap 0 R θ - 0 ≠ 0 := by
    intro θ h0
    have := norm_circleMap_zero R θ
    rw [sub_zero] at h0
    rw [h0, norm_zero, abs_of_pos hR] at this
    linarith
  have hc1 : ∀ θ : ℝ, ‖circleMap 0 R θ * Complex.I‖ = R := fun θ => by
    rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR]
  have hc2 : ∀ θ : ℝ, ‖1 / (circleMap 0 R θ - 0) ^ 2‖ = 1 / R ^ 2 := fun θ => by
    rw [norm_div, norm_one, norm_pow, sub_zero, norm_circleMap_zero, abs_of_pos hR]
  have hformula : ∀ y' ∈ ball y R, fderiv ℂ h y' v = (2 * ↑Real.pi * Complex.I)⁻¹ •
      ∫ θ in (0 : ℝ)..2 * Real.pi, (circleMap 0 R θ * Complex.I) •
        ((1 / (circleMap 0 R θ - 0) ^ 2) • h (y' + circleMap 0 R θ • v)) := by
    intro y' hy'
    have hy'5 : y' ∈ closedBall y (5 * R) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy')
    have hfd : DifferentiableOn ℂ (fun t : ℂ => h (y' + t • v)) (closedBall 0 R) := by
      intro t ht
      have hpt : y' + t • v ∈ closedBall y (5 * R) := by
        rw [mem_closedBall] at ht ⊢
        rw [dist_zero_right] at ht
        rw [mem_ball] at hy'
        have h1 : ‖t • v‖ ≤ R := by rw [norm_smul, hvn, mul_one]; exact ht
        calc dist (y' + t • v) y ≤ dist y' y + ‖t • v‖ := by
              rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
              exact norm_add_le _ _
          _ ≤ 5 * R := by linarith
      have hd : DifferentiableAt ℂ h (y' + t • v) := hh.differentiableAt (hU.mem_nhds (hsub5 hpt))
      exact (hd.comp t ((differentiableAt_const y').add
        (differentiableAt_id.smul_const v))).differentiableWithinAt
    have hc := DifferentiableOn.deriv_eq_smul_circleIntegral hR hfd
    have hci : (∮ z in C(0, R), (1 / (z - 0) ^ 2) • h (y' + z • v)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, (circleMap 0 R θ * Complex.I) •
          ((1 / (circleMap 0 R θ - 0) ^ 2) • h (y' + circleMap 0 R θ • v)) := by
      simp only [circleIntegral, deriv_circleMap]
    rw [← deriv_comp_line_zero_eq_fderiv h y' v (hh.differentiableAt (hU.mem_nhds (hsub5 hy'5))), ← hci, hc,
      inv_smul_smul₀]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcoef : Continuous (fun θ : ℝ => circleMap 0 R θ * Complex.I) :=
    (continuous_circleMap 0 R).mul continuous_const
  have hcoef2 : Continuous (fun θ : ℝ => 1 / (circleMap 0 R θ - 0) ^ 2) :=
    continuous_const.div (((continuous_circleMap 0 R).sub continuous_const).pow 2)
      fun θ => pow_ne_zero 2 (hne θ)
  have hFc : ∀ y' ∈ ball y R, Continuous (fun θ : ℝ => (circleMap 0 R θ * Complex.I) •
      ((1 / (circleMap 0 R θ - 0) ^ 2) • h (y' + circleMap 0 R θ • v))) := by
    intro y' hy'
    exact hcoef.smul (hcoef2.smul (hh.continuousOn.comp_continuous
      (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
      fun θ => hsub5 (hin y' hy' θ)))
  have hbd0 : 0 ≤ R * (1 / R ^ 2) * (M / R) :=
    mul_nonneg (mul_nonneg hR0' (by positivity)) (div_nonneg hM0 hR0')
  have hlip : ∀ θ : ℝ, LipschitzOnWith (Real.nnabs (R * (1 / R ^ 2) * (M / R)))
      (fun y' => (circleMap 0 R θ * Complex.I) •
        ((1 / (circleMap 0 R θ - 0) ^ 2) • h (y' + circleMap 0 R θ • v))) (ball y R) := by
    intro θ
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.coe_nnabs, abs_of_nonneg hbd0, dist_eq_norm, dist_eq_norm]
    simp only [smul_eq_mul]
    rw [← mul_sub, ← mul_sub, norm_mul (circleMap 0 R θ * Complex.I),
      norm_mul (1 / (circleMap 0 R θ - 0) ^ 2), hc1, hc2]
    have hl := norm_sub_translate_le_of_fderiv_bound h U hU hh y R M hR hsub5 hest _ (hpvn θ) a ha b hb
    calc R * (1 / R ^ 2 * ‖h (a + circleMap 0 R θ • v) - h (b + circleMap 0 R θ • v)‖)
        ≤ R * (1 / R ^ 2 * (M / R * ‖a - b‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) hR0'
      _ = R * (1 / R ^ 2) * (M / R) * ‖a - b‖ := by ring
  have hderivs : ∀ θ : ℝ, HasFDerivAt (fun y' => (circleMap 0 R θ * Complex.I) •
      ((1 / (circleMap 0 R θ - 0) ^ 2) • h (y' + circleMap 0 R θ • v)))
      ((circleMap 0 R θ * Complex.I) •
        ((1 / (circleMap 0 R θ - 0) ^ 2) • fderiv ℂ h (y + circleMap 0 R θ • v))) y := by
    intro θ
    have hpt : y + circleMap 0 R θ • v ∈ U := hsub5 (hin y (mem_ball_self hR) θ)
    have hd : HasFDerivAt h (fderiv ℂ h (y + circleMap 0 R θ • v)) (y + circleMap 0 R θ • v) :=
      (hh.differentiableAt (hU.mem_nhds hpt)).hasFDerivAt
    have h3 : HasFDerivAt (fun y'' => h (y'' + circleMap 0 R θ • v))
        (fderiv ℂ h (y + circleMap 0 R θ • v)) y := by
      have := hd.comp y ((hasFDerivAt_id y).add_const (circleMap 0 R θ • v))
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact (h3.const_smul (1 / (circleMap 0 R θ - 0) ^ 2)).const_smul (circleMap 0 R θ * Complex.I)
  have hm : Measurable (fun θ : ℝ => fderiv ℂ h (y + circleMap 0 R θ • v)) :=
    (measurable_fderiv ℂ h).comp
      (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const)).measurable
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (bound := fun _ => R * (1 / R ^ 2) * (M / R))
    (ball_mem_nhds y hR)
    (by
      filter_upwards [ball_mem_nhds y hR] with y' hy'
      exact (hFc y' hy').aestronglyMeasurable)
    ((hFc y (mem_ball_self hR)).intervalIntegrable _ _)
    ((hcoef.aestronglyMeasurable).smul ((hcoef2.aestronglyMeasurable).smul hm.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun θ _ => hlip θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hderivs θ)
  refine (key.2.differentiableAt.const_smul ((2 * ↑Real.pi * Complex.I)⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds y hR] with y' hy'
  exact hformula y' hy'
end ReciprocityTheory.L2DbarEstimates.I
