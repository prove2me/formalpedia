-- Prove2me | solution 1 for ChoresWMMS.multiscale_integral_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:33.860262+00:00
-- url     : https://prove2.me/submissions/e33f6015-86e4-4183-91f1-9f1053eaeaa1

import Mathlib

open MeasureTheory Set intervalIntegral

theorem solution (J : ℝ → ℝ) (ρ r : ℝ) (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hJ : IntervalIntegrable J volume ρ r) :
    ∫ s in ρ..r, (J s - ∫ q in ρ..s, J q / q) / s ^ 2 = (∫ q in ρ..r, J q / q) / r ∧
    (∫ s in ρ..r, Real.log s / s ^ 2) + Real.log r / r = (1 + Real.log ρ) / ρ - 1 / r ∧
    (∫ s in ρ..r, 1 / s) + 1 = 1 + Real.log (r / ρ) := by
  have hr0 : 0 < r := by linarith
  have hle : ρ ≤ r := le_of_lt hρr
  have hpos : ∀ x ∈ uIcc ρ r, 0 < x := by
    intro x hx; rw [uIcc_of_le hle] at hx; exact lt_of_lt_of_le hρ0 hx.1
  have hinvc : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc ρ r) :=
    ContinuousOn.inv₀ continuousOn_id (fun x hx => ne_of_gt (hpos x hx))
  set G : ℝ → ℝ := fun q => J q / q with hGdef
  have hG : IntervalIntegrable G volume ρ r := by
    have := hJ.mul_continuousOn hinvc
    exact this.congr (by intro x _; simp [hGdef, div_eq_mul_inv])
  set Q : ℝ → ℝ := fun x => ∫ q in ρ..x, G q with hQdef
  have hQac : AbsolutelyContinuousOnInterval Q ρ r :=
    hG.absolutelyContinuousOnInterval_intervalIntegral (c := ρ) left_mem_uIcc
  have hgac : AbsolutelyContinuousOnInterval (fun x : ℝ => x⁻¹) ρ r := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiffOn.inv contDiffOn_id
    intro x hx; exact ne_of_gt (hpos x hx)
  -- cancellation identity ∫ (J/s² - Q/s²) = Q r / r
  have hcanc : ∫ x in ρ..r, (G x * x⁻¹ - Q x * (x ^ 2)⁻¹) = Q r * r⁻¹ := by
    have key := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hQac hgac
    have hQρ : Q ρ = 0 := by simp [hQdef]
    rw [hQρ, zero_mul, sub_zero] at key
    rw [← key]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hG.ae_hasDerivAt_integral] with x hx hxI
    have hxI' : x ∈ uIcc ρ r := uIoc_subset_uIcc hxI
    have hd := hx hxI' ρ left_mem_uIcc
    have hx0 : x ≠ 0 := ne_of_gt (hpos x hxI')
    rw [hd.deriv]
    have : deriv (fun x : ℝ => x⁻¹) x = -(x ^ 2)⁻¹ := by
      rw [deriv_inv]
    rw [this]; ring
  -- the logarithmic integral
  have hlogint : ∫ x in ρ..r, Real.log x * (x ^ 2)⁻¹ =
      (1 + Real.log ρ) / ρ - (1 + Real.log r) / r := by
    have hderiv : ∀ x ∈ uIcc ρ r, HasDerivAt (fun x => -(1 + Real.log x) / x)
        (Real.log x * (x ^ 2)⁻¹) x := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (hpos x hx)
      have h1 : HasDerivAt (fun x => -(1 + Real.log x)) (-(x⁻¹)) x :=
        ((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_log hx0)).neg |>.congr_deriv (by ring)
      have h2 := h1.div (hasDerivAt_id' x) hx0
      exact h2.congr_deriv (by field_simp; ring)
    rw [integral_eq_sub_of_hasDerivAt hderiv]
    · ring
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul
      · exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (hpos x hx))
      · exact ContinuousOn.inv₀ (continuousOn_id.pow 2)
          (fun x hx => pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  have hinvint : ∫ x in ρ..r, x⁻¹ = Real.log (r / ρ) := integral_inv_of_pos hρ0 hr0
  refine ⟨?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv] at hcanc
    rw [← hcanc]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hpos x hx)
    simp only [hGdef, hQdef]
    field_simp
  · have e : ∫ s in ρ..r, Real.log s / s ^ 2 = ∫ x in ρ..r, Real.log x * (x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x _; simp [div_eq_mul_inv]
    rw [e, hlogint]
    field_simp
    ring
  · have e : ∫ s in ρ..r, 1 / s = ∫ x in ρ..r, x⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x _; simp
    rw [e, hinvint]; ring
