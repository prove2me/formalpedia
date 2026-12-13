-- Prove2me | solution 1 for ElliottHalberstam.LFunction_eq_zero_of_charProd_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:14:22.32972+00:00
-- url     : https://prove2.me/submissions/ce3c8def-285b-4bfa-bc8e-060d37df980d

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2} (hχ1 : χ1 ≠ 1)
    (hχ1sq : χ1 ^ 2 = 1) (hχ2 : χ2 ≠ 1) (h : charProd χ1 χ2 = 1) {β : ℝ} (hβ : 0 < β)
    (hz : LFunction χ1 β = 0) : LFunction χ2 β = 0 := by
  set ψ1 := changeLevel (Dvd.intro q2 rfl : q1 ∣ q1 * q2) χ1 with hψ1
  set ψ2 := changeLevel (Dvd.intro_left q1 rfl : q2 ∣ q1 * q2) χ2 with hψ2
  have h1 : ψ1 * ψ2 = 1 := h
  have h2 : ψ1 * ψ1 = 1 := by rw [← pow_two, hψ1, ← map_pow, hχ1sq, map_one]
  have hψ : ψ2 = ψ1 := by
    calc ψ2 = (ψ1 * ψ1) * ψ2 := by rw [h2, one_mul]
      _ = ψ1 * (ψ1 * ψ2) := by rw [mul_assoc]
      _ = ψ1 := by rw [h1, mul_one]
  have e1 := LFunction_changeLevel (Dvd.intro q2 rfl : q1 ∣ q1 * q2) χ1 (s := (β : ℂ))
    (Or.inl hχ1)
  have e2 := LFunction_changeLevel (Dvd.intro_left q1 rfl : q2 ∣ q1 * q2) χ2 (s := (β : ℂ))
    (Or.inl hχ2)
  rw [hz, zero_mul] at e1
  rw [← hψ2, hψ, e1] at e2
  rcases mul_eq_zero.mp e2.symm with h | h
  · exact h
  · exfalso
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : χ2 p * (p : ℂ) ^ (-(β : ℂ)) = 1 := by
      rw [sub_eq_zero] at hp0; exact hp0.symm
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlt : (p : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    have hn : ‖χ2 p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast p,
        Complex.norm_cpow_eq_rpow_re_of_pos hp0']
      simp only [Complex.neg_re, Complex.ofReal_re]
      calc ‖χ2 p‖ * (p : ℝ) ^ (-β) ≤ 1 * (p : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_right (χ2.norm_le_one _) (Real.rpow_nonneg hp0'.le _)
        _ < 1 := by linarith
    rw [h1, norm_one] at hn
    exact lt_irrefl _ hn
