-- Prove2me | solution 1 for JezernikReineke2026.remark_3_6_legendre
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:10:05.168167+00:00
-- url     : https://prove2.me/submissions/e33ea355-aaa9-4521-b65d-09d391a2140a

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (ξ C : ℝ) (hC : C < 1 / 2) (d : ℕ) (hd : 1 ≤ d)
    (h : (d : ℝ) * Int.fract (ξ * d) ≤ C) :
    ∃ m, ((⌊ξ * d⌋ : ℚ) / d) = Real.convergent ξ m := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  set q : ℚ := (⌊ξ * d⌋ : ℚ) / d with hq
  have hden : (q.den : ℝ) ≤ d := by
    have h1 : (q.den : ℤ) ∣ (d : ℤ) := by
      rw [hq, show ((⌊ξ * d⌋ : ℚ) / (d : ℚ)) = Rat.divInt ⌊ξ * d⌋ (d : ℤ) by rw [Rat.divInt_eq_div]; push_cast; rfl]
      exact Rat.den_dvd _ _
    have h2 : q.den ≤ d := by
      have := Int.le_of_dvd (by omega) h1; omega
    exact_mod_cast h2
  have hqR : (q : ℝ) = (⌊ξ * d⌋ : ℝ) / d := by rw [hq]; push_cast; rfl
  apply Real.exists_rat_eq_convergent
  have hfr0 := Int.fract_nonneg (ξ * d)
  have hdiff : ξ - (q : ℝ) = Int.fract (ξ * d) / d := by
    rw [hqR, Int.fract]; field_simp
  rw [hdiff, abs_of_nonneg (div_nonneg hfr0 hd0.le)]
  have hden0 : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hA : Int.fract (ξ * d) / d ≤ C / (d:ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hd0 (by positivity)]; nlinarith
  have hB : C / (d:ℝ) ^ 2 < 1 / (2 * (d:ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (d:ℝ), mul_pos hd0 hd0]
  have hC : 1 / (2 * (d:ℝ) ^ 2) ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  linarith


