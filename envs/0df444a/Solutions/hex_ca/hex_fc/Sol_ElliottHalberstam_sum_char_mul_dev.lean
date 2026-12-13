-- Prove2me | solution 1 for ElliottHalberstam.sum_char_mul_dev
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:57:34.737569+00:00
-- url     : https://prove2.me/submissions/8454044b-e513-411d-b5ba-fd27addc96bf

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

/-- `∑_{a mod q} χ(a) ψ(x; q, a) = ψ(x, χ)`. -/
theorem sum_char_mul_psiMod {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * (psiMod x q j : ℂ) = psiChar x χ := by
  classical
  simp only [psiMod, Complex.ofReal_sum, sum_filter, mul_sum]
  rw [sum_comm, psiChar]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [apply_ite (fun t : ℝ ↦ (t : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp [mul_comm]

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * ((psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient) =
      bdhCoeff x χ := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  simp only [mul_sub, sum_sub_distrib, sum_char_mul_psiMod, bdhCoeff, ← sum_mul]
  congr 1
  split_ifs with h
  · subst h
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    field_simp
  · rw [MulChar.sum_eq_zero_of_ne_one h, zero_mul]
