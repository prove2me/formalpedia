-- Prove2me | solution 1 for Sublemma.MO.mo_315834
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:32.226102+00:00
-- url     : https://prove2.me/submissions/eb19e7e1-6a9f-49f5-8cac-4e4ead50b247

import Mathlib

set_option autoImplicit false

namespace OMA.P_mo_315834

open Real Set

private noncomputable def wave (a x : ℝ) : ℝ :=
  (1 - cos x) + a * (1 - cos (√2 * x))

private theorem wave_derivative (a x : ℝ) :
    HasDerivAt (wave a) (sin x + (a * √2) * sin (√2 * x)) x := by
  have hlinear : HasDerivAt (fun t : ℝ => √2 * t) (√2) x := by
    simpa using (hasDerivAt_id x).const_mul (√2)
  have hcos : HasDerivAt (fun t : ℝ => cos (√2 * t))
      (-sin (√2 * x) * √2) x :=
    (Real.hasDerivAt_cos (√2 * x)).comp x hlinear
  have hconst := hasDerivAt_const x (1 : ℝ)
  convert (hconst.sub (Real.hasDerivAt_cos x)).add ((hconst.sub hcos).const_mul a)
    using 1 <;> first | rfl | ring

private theorem wave_even (a x : ℝ) : wave a (-x) = wave a x := by
  simp [wave, mul_neg, cos_neg]

private theorem wave_global_min (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : x ≠ 0) :
    wave a 0 < wave a x := by
  have hzero : wave a 0 = 0 := by simp [wave]
  rw [hzero]
  have hfirst : 0 ≤ 1 - cos x := sub_nonneg.mpr (cos_le_one x)
  have hsecond : 0 ≤ 1 - cos (√2 * x) := sub_nonneg.mpr (cos_le_one _)
  by_contra! h
  have hsum : (1 - cos x) + a * (1 - cos (√2 * x)) = 0 :=
    le_antisymm h (add_nonneg hfirst (mul_nonneg ha.le hsecond))
  have hcomponents := (add_eq_zero_iff_of_nonneg hfirst (mul_nonneg ha.le hsecond)).mp hsum
  have hc₁ : cos x = 1 := by linarith [hcomponents.1]
  have hc₂ : cos (√2 * x) = 1 := by
    have h := (mul_eq_zero.mp hcomponents.2).resolve_left ha.ne'
    linarith
  obtain ⟨k, hk⟩ := (cos_eq_one_iff x).mp hc₁
  obtain ⟨l, hl⟩ := (cos_eq_one_iff (√2 * x)).mp hc₂
  have hk₀ : (k : ℝ) ≠ 0 := by
    intro h
    apply hx
    simpa [h] using hk.symm
  have hmul : √2 * (k : ℝ) = (l : ℝ) := by
    apply mul_right_cancel₀ (show 2 * π ≠ 0 by positivity)
    rw [mul_assoc, hk, hl]
  exact (irrational_iff_ne_rational _).mp irrational_sqrt_two l k
    (by exact_mod_cast hk₀) ((eq_div_iff hk₀).mpr hmul)

private theorem wave_local_min (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hcont : Continuous (wave a)) : ∃ x : ℝ, 0 < x ∧ IsLocalMin (wave a) x := by
  have hm : 2 * π ∈ Icc π (3 * π) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hmid : wave a (2 * π) < 2 := by
    have h := mul_le_mul_of_nonneg_left (show 1 - cos (√2 * (2 * π)) ≤ 2 by
      linarith [neg_one_le_cos (√2 * (2 * π))]) ha.le
    simp only [wave, cos_two_pi, sub_self, zero_add]
    linarith
  have hend (z : ℝ) (hz : cos z = -1) : 2 ≤ wave a z := by
    have h := mul_nonneg ha.le (sub_nonneg.mpr (cos_le_one (√2 * z)))
    unfold wave
    rw [hz]
    linarith
  have hπ := hend π cos_pi
  have h3π : 2 ≤ wave a (3 * π) := by
    apply hend
    rw [show 3 * π = π + 2 * π by ring, cos_add_two_pi, cos_pi]
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨2 * π, hm⟩ hcont.continuousOn
  have hlt := (hmin hm).trans_lt hmid
  have hx' : x ∈ Ioo π (3 * π) := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · intro h
      rw [← h] at hlt
      exact (not_lt_of_ge hπ) hlt
    · intro h
      rw [h] at hlt
      exact (not_lt_of_ge h3π) hlt
  refine ⟨x, pi_pos.trans hx'.1, hmin.localize.isLocalMin ?_⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx') Ioo_subset_Icc_self

private theorem wave_derivative_bound (a : ℝ) (ha : 0 < a) (ha' : a < 1) (x : ℝ) :
    ‖deriv (wave a) x‖ ≤ 3 := by
  rw [(wave_derivative a x).deriv, Real.norm_eq_abs]
  have hr : √(2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hc : 0 ≤ a * √2 := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hca : a * √2 ≤ 2 :=
    (mul_le_mul_of_nonneg_right ha'.le (Real.sqrt_nonneg _)).trans (by simp [hr])
  calc
    _ ≤ |sin x| + |(a * √2) * sin (√2 * x)| := abs_add_le ..
    _ ≤ 1 + (a * √2) * 1 := by
      rw [abs_mul, abs_of_nonneg hc]
      exact add_le_add (abs_sin_le_one x) (mul_le_mul_of_nonneg_left (abs_sin_le_one _) hc)
    _ ≤ 3 := by linarith

private theorem wave_derivative_lipschitz (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    LipschitzWith 3 (deriv (wave a)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, (wave_derivative a x).deriv, (wave_derivative a y).deriv,
    NNReal.coe_ofNat]
  have hc : 0 ≤ a * √2 := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hsin : |sin (√2 * x) - sin (√2 * y)| ≤ √2 * |x - y| := by
    calc
      _ ≤ |√2 * x - √2 * y| := abs_sin_sub_sin_le _ _
      _ = _ := by rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ = |(sin x - sin y) + (a * √2) * (sin (√2 * x) - sin (√2 * y))| := by
      congr 1
      ring
    _ ≤ |sin x - sin y| + |(a * √2) * (sin (√2 * x) - sin (√2 * y))| :=
      abs_add_le ..
    _ ≤ |x - y| + (a * √2) * (√2 * |x - y|) := by
      rw [abs_mul, abs_of_nonneg hc]
      exact add_le_add (abs_sin_sub_sin_le x y) (mul_le_mul_of_nonneg_left hsin hc)
    _ = (1 + 2 * a) * |x - y| := by
      calc
        _ = (1 + a * (√2)^2) * |x - y| := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm a]
    _ ≤ 3 * |x - y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem wave_properties (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    Differentiable ℝ (wave a) ∧ Differentiable ℝ (deriv (wave a)) ∧
    ¬ ConvexOn ℝ univ (wave a) ∧
    (∀ x : ℝ, x ≠ 0 → wave a 0 < wave a x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin (wave a) x ∧ IsLocalMin (wave a) y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv (wave a) x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv (wave a))) := by
  have hd : Differentiable ℝ (wave a) := fun x => (wave_derivative a x).differentiableAt
  have hd' : Differentiable ℝ (deriv (wave a)) := by
    rw [show deriv (wave a) = (fun x => sin x + (a * √2) * sin (√2 * x)) from
      funext fun x => (wave_derivative a x).deriv]
    fun_prop
  obtain ⟨x, hx, hxmin⟩ := wave_local_min a ha ha' hd.continuous
  have hnegmin : IsLocalMin (wave a) (-x) := by
    have h : IsLocalMin (wave a) (-(-x)) := by simpa using hxmin
    simpa only [Function.comp_def, wave_even] using
      h.comp_continuous (g := fun t : ℝ => -t) (b := -x) continuous_neg.continuousAt
  refine ⟨hd, hd', ?_, wave_global_min a ha,
    ⟨x, -x, by linarith, hx.ne', by linarith, hxmin, hnegmin⟩,
    ⟨3, wave_derivative_bound a ha ha'⟩, ⟨3, wave_derivative_lipschitz a ha ha'⟩⟩
  intro hc
  exact (not_lt_of_ge (IsMinOn.of_isLocalMin_of_convex_univ hxmin hc 0))
    (wave_global_min a ha x hx.ne')

end OMA.P_mo_315834

theorem solution : ∃ f : ℝ → ℝ,
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ¬ ConvexOn ℝ Set.univ f ∧
    (∀ x : ℝ, x ≠ 0 → f 0 < f x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin f x ∧ IsLocalMin f y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv f x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv f)) := by
  exact ⟨OMA.P_mo_315834.wave (1/2), OMA.P_mo_315834.wave_properties (1/2) (by norm_num)
    (by norm_num)⟩
