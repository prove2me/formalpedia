-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_smooth_concave_clip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:36:15.060922+00:00
-- url     : https://prove2.me/submissions/f15a2ad1-f4ec-4e2f-bc0c-6b41441a4187

import Mathlib
import Theorems.hex_78.hex_98.Thm_AvramDividend_Classical_avram_locmoll_convolution_c2
import Theorems.hex_51.hex_f8.Thm_AvramDividend_Classical_avram_locmoll_normalised_kernel
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Smooth the concave minimum with a nonnegative one-sided kernel. -/
theorem solution
    (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧
      (∀ t, 0 ≤ deriv φ t ∧ deriv φ t ≤ 1) ∧
      (∀ t, iteratedDeriv 2 φ t ≤ 0) ∧
      (∀ u v, φ v - φ u ≤ deriv φ u * (v-u)) ∧
      (∀ t ≤ A, φ t = t) ∧
      (∃ B, ∀ t ≥ A+ε, φ t = B) ∧
      (∀ t, min t A ≤ φ t ∧ φ t ≤ min t (A+ε)) := by
  obtain ⟨ρ, hρi, hρ1, hρpos, hsupp, hρd, hρc⟩ :=
    avram_locmoll_normalised_kernel ε hε
  let f : ℝ → ℝ := fun t => min t A
  have hf : Monotone f := fun x y h => min_le_min h le_rfl
  obtain ⟨hi, hd⟩ := avram_locmoll_convolution_c2 f ρ hf hρd hρc
  obtain ⟨hir, _⟩ := avram_locmoll_convolution_c2 id ρ monotone_id hρd hρc
  have hr : Integrable (fun r : ℝ => ρ r * r) := by
    have h := (hir 0).neg
    simpa only [Pi.neg_def, id_eq, zero_sub, mul_neg, neg_neg] using h
  let φ : ℝ → ℝ := fun t => (∫ r, ρ r * f (t-r)) + ∫ r, ρ r*r
  have hφ : ContDiff ℝ 2 φ := hd.add contDiff_const
  have hdi : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hI (t : ℝ) : Integrable (fun r => ρ r * min t (A+r)) := by
    have hEq : (fun r => ρ r * min t (A+r)) =
        (fun r => ρ r * f (t-r)) + (fun r => ρ r*r) := by
      funext r
      dsimp [f]
      rw [← mul_add]
      congr 1
      rw [← min_add_add_right]
      ring_nf
    rw [hEq]
    exact (hi t).add hr
  have he (t : ℝ) : φ t = ∫ r, ρ r * min t (A+r) := by
    dsimp [φ]
    rw [← integral_add (hi t) hr]
    apply integral_congr_ae
    filter_upwards with r
    dsimp [f]
    rw [← mul_add]
    congr 1
    rw [← min_add_add_right]
    ring_nf
  have hconst (t : ℝ) : (∫ r : ℝ, ρ r*t) = t := by
    rw [integral_mul_const, hρ1, one_mul]
  have hmono : Monotone φ := by
    intro u v huv
    rw [he, he]
    apply integral_mono_ae (hI u) (hI v)
    filter_upwards [hρpos] with r hp
    exact mul_le_mul_of_nonneg_left (min_le_min huv le_rfl) hp
  have hmono2 : Monotone (fun t => t-φ t) := by
    intro u v huv
    have h := integral_mono_ae (hI v) ((hI u).add (hρi.mul_const (v-u))) (by
      filter_upwards [hρpos] with r hp
      dsimp
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hp
      rcases le_total u (A+r) with h|h
      · rw [min_eq_left h]
        linarith [min_le_left v (A+r)]
      · rw [min_eq_right h]
        linarith [min_le_right v (A+r)])
    simp only [Pi.add_apply] at h
    rw [integral_add (hI u) (hρi.mul_const (v-u)), hconst, ← he, ← he] at h
    linarith
  have hconc : ConvexOn ℝ univ (-φ) := by
    refine ⟨convex_univ, ?_⟩
    intro u hu v hv a b ha hb hab
    change -φ (a*u+b*v) ≤ a*(-φ u)+b*(-φ v)
    have h := integral_mono_ae ((hI u).const_mul a |>.add ((hI v).const_mul b))
      (hI (a*u+b*v)) (by
        filter_upwards [hρpos] with r hp
        dsimp
        have h1 := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left u (A+r)) ha)
          (mul_le_mul_of_nonneg_left (min_le_left v (A+r)) hb)
        have h2 := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_right u (A+r)) ha)
          (mul_le_mul_of_nonneg_left (min_le_right v (A+r)) hb)
        rw [← add_mul, hab, one_mul] at h2
        have h3 := mul_le_mul_of_nonneg_left (le_min h1 h2) hp
        linarith)
    simp only [Pi.add_apply] at h
    rw [integral_add ((hI u).const_mul a) ((hI v).const_mul b),
      integral_const_mul, integral_const_mul, ← he, ← he, ← he] at h
    linarith
  have hdn : Differentiable ℝ (-φ) := hdi.neg
  have hanti : Antitone (deriv φ) := by
    intro u v huv
    have h := hconc.monotoneOn_deriv (fun x _ => hdn x) (mem_univ u) (mem_univ v) huv
    rw [deriv.neg, deriv.neg] at h
    linarith
  have hid (t : ℝ) (ht : t ≤ A) : φ t = t := by
    rw [he]
    conv_rhs => rw [← hconst t]
    apply integral_congr_ae
    filter_upwards [hsupp] with r hs
    by_cases hz : ρ r = 0
    · simp [hz]
    · rw [min_eq_left (by have := (hs hz).1; linarith)]
  refine ⟨φ, hφ, hid 0 hA, ?_, ?_, ?_, hid, ?_, ?_⟩
  · intro t
    refine ⟨hmono.deriv_nonneg, ?_⟩
    have h := hmono2.deriv_nonneg (x := t)
    change 0 ≤ deriv (id - φ) t at h
    rw [deriv_sub differentiableAt_id (hdi t), deriv_id'] at h
    linarith
  · intro t
    rw [show (2:ℕ)=1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hanti.deriv_nonpos
  · intro u v
    rcases lt_trichotomy u v with h|rfl|h
    · have hh := hconc.deriv_le_slope (mem_univ u) (mem_univ v) h (hdn u)
      rw [deriv.neg, slope_def_field] at hh
      change -deriv φ u ≤ (-φ v - -φ u) / (v-u) at hh
      have := (le_div_iff₀ (sub_pos.mpr h)).mp hh
      linarith
    · simp
    · have hh := hconc.slope_le_deriv (mem_univ v) (mem_univ u) h (hdn u)
      rw [deriv.neg, slope_def_field] at hh
      change (-φ u - -φ v) / (u-v) ≤ -deriv φ u at hh
      have := (div_le_iff₀ (sub_pos.mpr h)).mp hh
      linarith
  · refine ⟨∫ r, ρ r*(A+r), ?_⟩
    intro t ht
    rw [he]
    apply integral_congr_ae
    filter_upwards [hsupp] with r hs
    by_cases hz : ρ r = 0
    · simp [hz]
    · rw [min_eq_right (by have := (hs hz).2; linarith)]
  · intro t
    constructor
    · rw [he, ← hconst (min t A)]
      apply integral_mono_ae (hρi.mul_const _) (hI t)
      filter_upwards [hρpos, hsupp] with r hp hs
      by_cases hz : ρ r = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          (min_le_min le_rfl (by have := (hs hz).1; linarith)) hp
    · rw [he, ← hconst (min t (A+ε))]
      apply integral_mono_ae (hI t) (hρi.mul_const _)
      filter_upwards [hρpos, hsupp] with r hp hs
      by_cases hz : ρ r = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          (min_le_min le_rfl (by have := (hs hz).2; linarith)) hp
