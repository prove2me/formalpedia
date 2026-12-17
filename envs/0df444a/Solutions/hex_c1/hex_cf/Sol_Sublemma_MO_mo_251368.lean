-- Prove2me | solution 1 for Sublemma.MO.mo_251368
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:52.8495+00:00
-- url     : https://prove2.me/submissions/9ad6e13d-05fb-4fb7-963c-150a1c9c4634

import Mathlib

set_option autoImplicit false

-- Problem: mo-251368
-- Credit: @Kaarssteun

theorem solution : ∀ z : ℝ, 0 < z →
    (Summable (fun n : ℕ => z ^ (((harmonic (n + 1) : ℚ)) : ℝ)) ↔ z < Real.exp (-1)) := by
  intro z hz
  have hlow : ∀ n : ℕ, Real.log ((n + 2 : ℕ) : ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) :=
    fun n => log_add_one_le_harmonic (n + 1)
  have hup : ∀ n : ℕ, ((harmonic (n + 1) : ℚ) : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) :=
    fun n => harmonic_le_one_add_log (n + 1)
  constructor
  · intro hs
    by_contra hlt
    rw [not_lt] at hlt
    have hlog : -1 ≤ Real.log z := by
      have := Real.log_le_log (Real.exp_pos _) hlt
      rwa [Real.log_exp] at this
    have hcmp : ∀ n : ℕ,
        Real.exp (-1) * ((n + 1 : ℕ) : ℝ)⁻¹ ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
      intro n
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hh : 0 ≤ ((harmonic (n + 1) : ℚ) : ℝ) :=
        le_trans (Real.log_nonneg (by norm_cast; omega)) (hlow n)
      rw [Real.rpow_def_of_pos hz]
      have he : Real.exp (-1) * ((n + 1 : ℕ) : ℝ)⁻¹ =
          Real.exp (-(1 + Real.log ((n + 1 : ℕ) : ℝ))) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hn]
      rw [he]
      apply Real.exp_le_exp.mpr
      nlinarith [hup n, mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log z + 1) hh]
    have hs2 : Summable (fun n : ℕ => Real.exp (-1) * ((n + 1 : ℕ) : ℝ)⁻¹) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hcmp hs
    have hs3 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine (hs2.mul_left (Real.exp 1)).congr (fun n => ?_)
      rw [← mul_assoc, ← Real.exp_add]
      simp
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs3)
  · intro hlt
    have hlog : Real.log z < -1 := by
      have := Real.log_lt_log hz hlt
      rwa [Real.log_exp] at this
    have hs : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ Real.log z) :=
      (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr hlog)
    refine Summable.of_nonneg_of_le (fun n => (Real.rpow_pos_of_pos hz _).le) (fun n => ?_) hs
    have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hn]
    apply Real.exp_le_exp.mpr
    nlinarith [hlow n, mul_nonneg (sub_nonneg.mpr (hlow n)) (by linarith : (0 : ℝ) ≤ -Real.log z)]
