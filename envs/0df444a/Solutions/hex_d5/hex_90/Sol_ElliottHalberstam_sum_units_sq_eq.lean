-- Prove2me | solution 1 for ElliottHalberstam.sum_units_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:58:21.793578+00:00
-- url     : https://prove2.me/submissions/e7a6d9fb-0772-4bf0-8312-4b1d5b576af0

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_7c.hex_79.Thm_ElliottHalberstam_sum_characters_normSq
import Theorems.hex_1b.hex_ef.Thm_ElliottHalberstam_sum_isUnit_eq
import Theorems.hex_ca.hex_fc.Thm_ElliottHalberstam_sum_char_mul_dev

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖bdhCoeff x χ‖ ^ 2 := by
  classical
  have h := sum_characters_normSq (q := q)
    (fun j ↦ (psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient)
  simp only [sum_char_mul_dev] at h
  rw [h, ← sum_isUnit_eq (fun j : ZMod q ↦ (psiMod x q j - Chebyshev.psi x / (q.totient : ℝ)) ^ 2)]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
