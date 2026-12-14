-- Prove2me | solution 1 for BuenoPerez2026.tau_asymp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:06:03.480908+00:00
-- url     : https://prove2.me/submissions/b553a57f-a9f0-49c0-a5d6-463536d7eb99

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    |tau n - (1 - 1 / (n : ℝ))| ≤ 4 / (n : ℝ) ^ 2 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ ((n:ℝ)-2)^2+4 by positivity)
  have hs0 := Real.sqrt_nonneg (((n:ℝ)-2)^2+4)
  have hm : tau n * (n - tau n) = n - 2 := by
    unfold tau; linear_combination (-1/4 : ℝ) * hs2
  have hmem : 0 < tau n ∧ tau n < 1 := by
    unfold tau; constructor <;> nlinarith
  obtain ⟨h0, h1⟩ := hmem
  set t := tau n
  have hn0 : (0:ℝ) < n := by linarith
  have key : t - (1 - 1 / (n:ℝ)) = (t^2 - 1) / n := by
    field_simp; linear_combination hm
  rw [key, abs_div, abs_of_pos hn0, abs_of_nonpos (by nlinarith), div_le_div_iff₀ hn0 (by positivity)]
  have h3 : (n:ℝ) * (1 - t) ≤ 2 := by nlinarith
  nlinarith [mul_nonneg hn0.le (sub_nonneg.2 h1.le)]


