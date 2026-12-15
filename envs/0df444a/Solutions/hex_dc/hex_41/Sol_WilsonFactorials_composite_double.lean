-- Prove2me | solution 1 for WilsonFactorials.composite_double
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:42.549574+00:00
-- url     : https://prove2.me/submissions/ba23cd90-af03-45ab-b527-b73a1b7d6c64

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

private lemma two_slots {a b m : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ m) :
    a * b ∣ m ! := by
  apply dvd_trans _ (factorial_dvd_factorial hb)
  obtain ⟨b | b⟩ := b
  · omega
  rw [factorial_succ, mul_comm a]
  exact mul_dvd_mul_left _ (dvd_factorial ha (by omega))

theorem solution (n : ℕ) (ho : Odd n) (hn : 9 < n) (hc : ¬ n.Prime) :
    n ∣ doubleFactorial (n - 1) := by
  obtain ⟨a, ⟨b, he⟩, ha, hlt⟩ := exists_dvd_of_not_prime2 (by omega) hc
  obtain ⟨m, hm⟩ := ho
  have hb : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  rw [show n - 1 = 2 * m by omega, doubleFactorial_two_mul]
  apply dvd_mul_of_dvd_right
  have am : a ≤ m := by have := Nat.mul_le_mul_left a hb; omega
  have bm : b ≤ m := by have := Nat.mul_le_mul_right b ha; omega
  rw [he]
  rcases lt_trichotomy a b with h | h | h
  · exact two_slots (by omega) h bm
  · subst b
    have h5 : 5 ≤ a := by
      by_contra! h
      interval_cases a <;> omega
    have h2 : 2 * a ≤ m := by have := Nat.mul_le_mul_left a h5; omega
    exact dvd_trans (mul_dvd_mul_left a (dvd_mul_left a 2))
      (two_slots (by omega) (by omega) h2)
  · rw [mul_comm]
    exact two_slots (by omega) h am
