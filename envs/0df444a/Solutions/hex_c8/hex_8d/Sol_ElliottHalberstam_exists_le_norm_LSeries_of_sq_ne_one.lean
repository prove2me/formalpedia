-- Prove2me | solution 1 for ElliottHalberstam.exists_le_norm_LSeries_of_sq_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:01.649238+00:00
-- url     : https://prove2.me/submissions/a267b67a-9d8e-4890-af52-1f6fc7d5edb3

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_9f.hex_61.Thm_ElliottHalberstam_exists_norm_LSeries_char_le_zero
import Theorems.hex_23.hex_53.Thm_ElliottHalberstam_exists_norm_LSeries_principal_real_le
import Theorems.hex_45.hex_e8.Thm_ElliottHalberstam_le_of_three_four_one
import Theorems.hex_d9.hex_3e.Thm_ElliottHalberstam_one_add_log_le_two_mul

section
open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- Rewriting `s` in the form used by Mathlib's 3-4-1 inequality. -/
theorem eq_one_add_add (s : ℂ) :
    s = 1 + ((s.re - 1 : ℝ) : ℂ) + Complex.I * (s.im : ℂ) := by
  apply Complex.ext <;> simp

theorem norm_one_add_add_two_le (s : ℂ) :
    ‖1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ)‖ ≤ 2 * ‖s‖ := by
  have e : 1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ)
      = s + Complex.I * (s.im : ℂ) := by
    conv_rhs => rw [eq_one_add_add s]
    simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [Complex.abs_im_le_norm s]

end ElliottHalberstam
end

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      c * (s.re - 1) ^ (3 / 4 : ℝ) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_LSeries_char_le_zero
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_LSeries_principal_real_le
  refine ⟨1 / (Cp * (2 * C₀)), by positivity, fun q _ χ hχ2 s hs hs2 ↦ ?_⟩
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hlog0 : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have h341 := DirichletCharacter.norm_LSeries_product_ge_one χ hx s.im
  rw [← eq_one_add_add s, norm_mul, norm_mul, norm_pow, norm_pow] at h341
  set s' : ℂ := 1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ) with hs'
  have hs're : s'.re = s.re := by simp [hs']
  have hs'n : 1 ≤ ‖s'‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm s'); rw [hs're] at this; linarith
  have hPa : ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + ((s.re - 1 : ℝ) : ℂ))‖
      ≤ Cp * T / (s.re - 1) := by
    refine (hp q _ hx hx1).trans (div_le_div_of_nonneg_right ?_ hx.le)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : Real.log q ≤ Real.log (q * ‖s‖) := Real.log_le_log (by linarith) (by nlinarith)
    rw [hT]; linarith
  have hRb : ‖LSeries (fun n : ℕ ↦ (χ ^ 2 : DirichletCharacter ℂ q) n) s'‖
      ≤ 2 * C₀ * T / 1 := by
    refine (h₀ q (χ ^ 2) hχ2 s' (by rw [hs're]; exact hs.le)).trans ?_
    have := one_add_log_le_two_mul (q := q) hsn hs'n (norm_one_add_add_two_le s)
    rw [div_one]
    have hC0 : 0 ≤ C₀ := by linarith
    nlinarith
  have key := le_of_three_four_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h341 hx hT1
    hCp (show 1 ≤ 2 * C₀ by linarith) one_pos le_rfl hPa hRb rfl
  rw [mul_one] at key
  exact key
