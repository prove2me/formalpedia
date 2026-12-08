-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_rate_quadratic_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:37:28.415389+00:00
-- url     : https://prove2.me/submissions/7e8e53ac-19ea-4d23-b96d-198e3204fee3

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace BOLDSelect.Balance

lemma pv_psi_lower' (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (r - t) ^ 2 ≤ r ^ 2 * Real.log (r ^ 2 / t ^ 2) - r ^ 2 + t ^ 2 := by
  have hlog : Real.log (r ^ 2 / t ^ 2) = 2 * Real.log (r / t) := by
    rw [← div_pow, Real.log_pow]; push_cast; ring
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hr ht)
  rw [inv_div] at h1
  rw [hlog]
  have h3 : r ^ 2 * (1 - t / r) = r ^ 2 - r * t := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r), h3]

lemma pv_psi_lower (U θ : ℝ) (hU : 0 < U) (hθ : 0 < θ) :
    (Real.sqrt U - Real.sqrt θ) ^ 2 ≤ U * Real.log (U / θ) - U + θ := by
  have h := pv_psi_lower' (Real.sqrt U) (Real.sqrt θ) (Real.sqrt_pos.2 hU) (Real.sqrt_pos.2 hθ)
  rwa [Real.sq_sqrt hU.le, Real.sq_sqrt hθ.le] at h

lemma pv_psi_upper (U θ : ℝ) (hU : 0 < U) (hθ : 0 < θ) :
    U * Real.log (U / θ) - U + θ ≤ (U - θ) ^ 2 / θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hU hθ)
  have h2 : U * Real.log (U / θ) ≤ U * (U / θ - 1) := mul_le_mul_of_nonneg_left h hU.le
  have e : U * (U / θ - 1) - U + θ = (U - θ) ^ 2 / θ := by field_simp; ring
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (a k θs θx : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 < θx) (hxs : θx < θs) (U : ℝ)
    (hU : U = Real.exp ((a * Real.log θs + k * Real.log θx) / (a + k))) :
    U * Real.log (U / θs) - U + θs ≤
      4 * (θs / θx) ^ 2 * (k / a) ^ 2 * (U * Real.log (U / θx) - U + θx) := by
  have hs : 0 < θs := hx.trans hxs
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hak : 0 < a + k := by linarith
  have hlogU : Real.log U = (a * Real.log θs + k * Real.log θx) / (a + k) := by
    rw [hU, Real.log_exp]
  have hL : Real.log θx < Real.log θs := Real.log_lt_log hx hxs
  have key : a * (Real.log θs - Real.log U) = k * (Real.log U - Real.log θx) := by
    rw [hlogU]; field_simp; ring
  have hLx : Real.log θx ≤ Real.log U := by
    rw [hlogU, le_div_iff₀ hak]; nlinarith
  have hLs : Real.log U ≤ Real.log θs := by
    rw [hlogU, div_le_iff₀ hak]; nlinarith
  have hUx : θx ≤ U := (Real.log_le_log_iff hx hU0).1 hLx
  have hUs : U ≤ θs := (Real.log_le_log_iff hU0 hs).1 hLs
  -- (A) θs - U ≤ θs (log θs - log U)
  have hA : θs - U ≤ θs * (Real.log θs - Real.log U) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hs hU0)
    rw [inv_div, Real.log_div hs.ne' hU0.ne'] at h1
    have : θs * (1 - U / θs) = θs - U := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
  -- (B) log U - log θx ≤ (U - θx)/θx
  have hB : Real.log U - Real.log θx ≤ (U - θx) / θx := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hU0 hx)
    rw [Real.log_div hU0.ne' hx.ne'] at h1
    have : U / θx - 1 = (U - θx) / θx := by field_simp
    linarith
  -- (C) U - θx ≤ 2 √θs (√U - √θx)
  set E := Real.sqrt U - Real.sqrt θx with hE
  have hsU : Real.sqrt U ≤ Real.sqrt θs := Real.sqrt_le_sqrt hUs
  have hsx : Real.sqrt θx ≤ Real.sqrt U := Real.sqrt_le_sqrt hUx
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hC : U - θx ≤ 2 * Real.sqrt θs * E := by
    have e : U - θx = E * (Real.sqrt U + Real.sqrt θx) := by
      rw [hE]; nlinarith [Real.sq_sqrt hU0.le, Real.sq_sqrt hx.le]
    rw [e]
    have : Real.sqrt U + Real.sqrt θx ≤ 2 * Real.sqrt θs := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hE0]
  -- combine: a (θs - U) ≤ 2 θs √θs k / θx * E
  have hD : a * (θs - U) ≤ 2 * θs * Real.sqrt θs * k / θx * E := by
    have s1 : a * (θs - U) ≤ θs * (a * (Real.log θs - Real.log U)) := by nlinarith
    rw [key] at s1
    have s2 : θs * (k * (Real.log U - Real.log θx)) ≤ θs * (k * ((U - θx) / θx)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hk) hs.le
    have s3 : θs * (k * ((U - θx) / θx)) ≤ θs * (k * ((2 * Real.sqrt θs * E) / θx)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply mul_le_mul_of_nonneg_left _ hk
      exact div_le_div_of_nonneg_right hC hx.le
    have e : θs * (k * ((2 * Real.sqrt θs * E) / θx)) = 2 * θs * Real.sqrt θs * k / θx * E := by
      ring
    linarith
  have hD0 : 0 ≤ a * (θs - U) := mul_nonneg ha.le (by linarith)
  have hsq : (a * (θs - U)) ^ 2 ≤ (2 * θs * Real.sqrt θs * k / θx * E) ^ 2 :=
    pow_le_pow_left₀ hD0 hD 2
  have hss : Real.sqrt θs ^ 2 = θs := Real.sq_sqrt hs.le
  have hup := pv_psi_upper U θs hU0 hs
  have hlow := pv_psi_lower U θx hU0 hx
  rw [← hE] at hlow
  -- (θs - U)^2 / θs ≤ 4 (θs/θx)^2 (k/a)^2 E^2
  have hmain : (U - θs) ^ 2 / θs ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * E ^ 2 := by
    rw [div_le_iff₀ hs]
    have e1 : (U - θs) ^ 2 = (a * (θs - U)) ^ 2 / a ^ 2 := by field_simp; ring
    have e2 : (2 * θs * Real.sqrt θs * k / θx * E) ^ 2 =
        4 * θs ^ 2 * Real.sqrt θs ^ 2 * k ^ 2 / θx ^ 2 * E ^ 2 := by ring
    rw [e1, div_le_iff₀ (by positivity)]
    rw [e2, hss] at hsq
    have e3 : 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * E ^ 2 * θs * a ^ 2 =
        4 * θs ^ 2 * θs * k ^ 2 / θx ^ 2 * E ^ 2 := by field_simp
    rw [e3]
    linarith
  have hfac : 0 ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 := by positivity
  calc U * Real.log (U / θs) - U + θs ≤ (U - θs) ^ 2 / θs := hup
    _ ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * E ^ 2 := hmain
    _ ≤ 4 * (θs / θx) ^ 2 * (k / a) ^ 2 * (U * Real.log (U / θx) - U + θx) :=
        mul_le_mul_of_nonneg_left hlow hfac
