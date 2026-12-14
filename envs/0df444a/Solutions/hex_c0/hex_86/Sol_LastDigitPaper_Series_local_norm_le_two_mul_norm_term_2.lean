-- Prove2me | solution 2 for LastDigitPaper.Series.local_norm_le_two_mul_norm_term
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:54:08.315475+00:00
-- url     : https://prove2.me/submissions/323aed9a-7f90-46f6-b140-02bf8a1a498b

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

theorem solution (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    ‖LastDigitPaper.Series.zetaLocal p s‖ ≤ 2 * ‖LSeries.term (fun n => (Λ n : ℂ)) s (p : ℕ)‖ := by
  have hp : 0 < (p : ℕ) := p.prop.pos
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hnorm : ‖((p : ℕ) : ℂ) ^ s‖ = ((p : ℕ) : ℝ) ^ s.re :=
    Complex.norm_natCast_cpow_of_pos hp s
  have hge : (2 : ℝ) ≤ ‖((p : ℕ) : ℂ) ^ s‖ := by
    rw [hnorm]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
      _ ≤ 2 ^ s.re := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
      _ ≤ ((p : ℕ) : ℝ) ^ s.re := Real.rpow_le_rpow (by norm_num) h2 (by linarith)
  have hlow : ‖((p : ℕ) : ℂ) ^ s‖ / 2 ≤ ‖((p : ℕ) : ℂ) ^ s - 1‖ := by
    have := norm_sub_norm_le (((p : ℕ) : ℂ) ^ s) 1
    rw [norm_one] at this
    linarith
  have hpos : 0 < ‖((p : ℕ) : ℂ) ^ s‖ := by linarith
  rw [LSeries.term_of_ne_zero hp.ne', vonMangoldt_apply_prime p.prop]
  unfold LastDigitPaper.Series.zetaLocal
  rw [norm_div, norm_div]
  have hq : 0 < ‖((p : ℕ) : ℂ) ^ s - 1‖ := by linarith
  rw [div_le_iff₀ hq]
  have : 2 * (‖(Real.log ((p : ℕ) : ℝ) : ℂ)‖ / ‖((p : ℕ) : ℂ) ^ s‖) * ‖((p : ℕ) : ℂ) ^ s - 1‖
      ≥ 2 * (‖(Real.log ((p : ℕ) : ℝ) : ℂ)‖ / ‖((p : ℕ) : ℂ) ^ s‖) * (‖((p : ℕ) : ℂ) ^ s‖ / 2) := by
    gcongr
  have e : 2 * (‖(Real.log ((p : ℕ) : ℝ) : ℂ)‖ / ‖((p : ℕ) : ℂ) ^ s‖) * (‖((p : ℕ) : ℂ) ^ s‖ / 2)
      = ‖(Real.log ((p : ℕ) : ℝ) : ℂ)‖ := by
    field_simp
  linarith
