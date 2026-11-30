-- Prove2me | solution 1 for FoundationsML.MultiClass.decoupled_power_models_and_truncated_model_defect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:00:04.927951+00:00
-- url     : https://prove2.me/submissions/c7ab6849-88f7-4f98-ae76-96146fb62a4c

import Mathlib

open Real

/-- tangent inequality for `x ↦ x^p` (p ≥ 1) at `xs ≥ 0`, valid for `x ≥ 0` -/
private theorem ZDPAux_tangent (p xs x : ℝ) (hp : 1 ≤ p) (hxs : 0 ≤ xs) (hx : 0 ≤ x) :
    xs ^ p + p * xs ^ (p - 1) * (x - xs) ≤ x ^ p := by
  rcases hxs.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_rpow (by linarith), sub_zero]
    rcases (show p - 1 = 0 ∨ 0 < p - 1 by
      rcases (sub_nonneg.2 hp).eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h) with h | h
    · rw [h, rpow_zero]
      have : p = 1 := by linarith
      rw [this, rpow_one]; linarith
    · rw [zero_rpow h.ne']; simp; exact rpow_nonneg hx p
  · have hs : -1 ≤ x / xs - 1 := by have := div_nonneg hx hpos.le; linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hp
    have e : x = xs * (1 + (x / xs - 1)) := by field_simp; ring
    have hxp : x ^ p = xs ^ p * (1 + (x / xs - 1)) ^ p := by
      conv_lhs => rw [e]
      exact mul_rpow hpos.le (by linarith)
    have hpm : xs ^ (p - 1) = xs ^ p / xs := by
      rw [rpow_sub hpos, rpow_one]
    rw [hxp, hpm]
    have : xs ^ p + p * (xs ^ p / xs) * (x - xs) = xs ^ p * (1 + p * (x / xs - 1)) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hb (rpow_nonneg hpos.le p)

theorem solution (p : ℝ) (hp : 1 < p) :
    (∀ r : ℝ, 0 ≤ r →
      0 ≤ r ^ (1 / (p - 1)) ∧ r = (r ^ (1 / (p - 1))) ^ (p - 1) ∧
      (∀ x : ℝ, -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤ -r * x + |x| ^ p / p) ∧
      (∀ x : ℝ, -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤
        -r * x + (max x 0) ^ p / p) ∧
      (r ^ (1 / (p - 1)) ≤ 1 ↔ r ≤ 1)) ∧
    (∀ u : ℝ, min ((max u 0) ^ p) (p * (u - 1) + 1) / p = u - 1 + 1 / p) ∧
    (∀ r : ℝ, r < 1 → ∀ M : ℝ, ∃ x : ℝ, -r * x + min ((max x 0) ^ p) (p * (x - 1) + 1) / p < M) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ x : ℝ,
      -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤
        -r * x + (if x ≤ 1 then (max x 0) ^ p / p else x - 1 + 1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- core facts about xs = r^(1/(p-1))
  have core : ∀ r : ℝ, 0 ≤ r → 0 ≤ r ^ (1 / (p - 1)) ∧ r = (r ^ (1 / (p - 1))) ^ (p - 1) ∧
      ∀ x : ℝ, 0 ≤ x → -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤ -r * x + x ^ p / p := by
    intro r hr
    set xs := r ^ (1 / (p - 1))
    have hxs0 : 0 ≤ xs := rpow_nonneg hr _
    have hrx : r = xs ^ (p - 1) := by
      simp only [xs]; rw [← rpow_mul hr]
      have : 1 / (p - 1) * (p - 1) = 1 := by field_simp
      rw [this, rpow_one]
    refine ⟨hxs0, hrx, fun x hx => ?_⟩
    have ht := ZDPAux_tangent p xs x hp.le hxs0 hx
    rw [← hrx] at ht
    have h1 : (-r * xs * p + xs ^ p) / p ≤ (-r * x * p + x ^ p) / p := by
      apply div_le_div_of_nonneg_right _ hp0.le; nlinarith
    have e1 : -r * xs + xs ^ p / p = (-r * xs * p + xs ^ p) / p := by field_simp
    have e2 : -r * x + x ^ p / p = (-r * x * p + x ^ p) / p := by field_simp
    rw [e1, e2]; exact h1
  -- value at xs is ≤ 0
  have hval : ∀ r : ℝ, 0 ≤ r → -r * r ^ (1 / (p - 1)) + (r ^ (1 / (p - 1))) ^ p / p ≤ 0 := by
    intro r hr
    obtain ⟨hxs0, hrx, _⟩ := core r hr
    set xs := r ^ (1 / (p - 1))
    have : r * xs = xs ^ p := by
      rw [hrx, ← rpow_add_one' hxs0 (by linarith : p - 1 + 1 ≠ 0)]; ring_nf
    have hxp : 0 ≤ xs ^ p := rpow_nonneg hxs0 p
    have : -r * xs + xs ^ p / p = xs ^ p * (1 / p - 1) := by rw [neg_mul, this]; ring
    rw [this]
    apply mul_nonpos_of_nonneg_of_nonpos hxp
    rw [sub_nonpos, div_le_one hp0]; linarith
  have hlin : ∀ u : ℝ, min ((max u 0) ^ p) (p * (u - 1) + 1) / p = u - 1 + 1 / p := by
    intro u
    have hmin : min ((max u 0) ^ p) (p * (u - 1) + 1) = p * (u - 1) + 1 := by
      apply min_eq_right
      rcases le_or_gt 0 u with hu | hu
      · rw [max_eq_left hu]
        have := ZDPAux_tangent p 1 u hp.le zero_le_one hu
        rw [one_rpow, one_rpow] at this; linarith
      · rw [max_eq_right hu.le, zero_rpow hp0.ne']; nlinarith
    rw [hmin]; field_simp
  refine ⟨fun r hr => ?_, hlin, fun r hr M => ?_, fun r hr0 hr1 x => ?_⟩
  · obtain ⟨hxs0, hrx, hcore⟩ := core r hr
    refine ⟨hxs0, hrx, fun x => ?_, fun x => ?_, ?_⟩
    · rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact hcore x hx
      · have h1 := hval r hr
        have h2 : 0 ≤ |x| ^ p / p := div_nonneg (rpow_nonneg (abs_nonneg _) _) hp0.le
        nlinarith
    · rcases le_or_gt 0 x with hx | hx
      · rw [max_eq_left hx]; exact hcore x hx
      · rw [max_eq_right hx.le, zero_rpow hp0.ne', zero_div, add_zero]
        have h1 := hval r hr; nlinarith
    · constructor
      · intro h
        rw [hrx]
        calc (r ^ (1 / (p - 1))) ^ (p - 1) ≤ 1 ^ (p - 1) := rpow_le_rpow hxs0 h hp1.le
          _ = 1 := one_rpow _
      · intro h
        calc r ^ (1 / (p - 1)) ≤ 1 ^ (1 / (p - 1)) := rpow_le_rpow hr h (by positivity)
          _ = 1 := one_rpow _
  · -- linear with positive slope 1 - r: go to -∞
    refine ⟨(M - 1) / (1 - r) - |1 / p| - 1, ?_⟩
    rw [hlin]
    have h1r : 0 < 1 - r := by linarith
    set x := (M - 1) / (1 - r) - |1 / p| - 1
    have : -r * x + (x - 1 + 1 / p) = (1 - r) * x - 1 + 1 / p := by ring
    rw [this]
    have hx : (1 - r) * x = M - 1 - (1 - r) * (|1 / p| + 1) := by
      simp only [x]; field_simp; ring
    rw [hx]
    have hp' : 1 / p < 1 := by rw [div_lt_one hp0]; linarith
    have := mul_pos h1r (by positivity : (0:ℝ) < |1 / p| + 1)
    linarith
  · obtain ⟨hxs0, hrx, hcore⟩ := core r hr0
    split_ifs with hx1
    · rcases le_or_gt 0 x with hx | hx
      · rw [max_eq_left hx]; exact hcore x hx
      · rw [max_eq_right hx.le, zero_rpow hp0.ne', zero_div, add_zero]
        have h1 := hval r hr0; nlinarith
    · push Not at hx1
      have h1 := hcore 1 zero_le_one
      rw [one_rpow] at h1
      nlinarith
