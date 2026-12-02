-- Prove2me | solution 1 for CohenSelfridge1975.example_113921
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:45:56.452025+00:00
-- url     : https://prove2.me/submissions/7717455b-a17d-49be-bb41-9672505acd73

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace CS1975Ex

theorem dvd_or {q a b : ℕ} (hq : q.Prime) (h : q ∣ a * b) : q ∣ a ∨ q ∣ b :=
  (Nat.Prime.dvd_mul hq).1 h

theorem eq_of_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).1 h

theorem np (v d : ℕ) (h2 : 2 ≤ d) (hlt : d < v) (hd : v % d = 0) : ¬ v.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) h2 hlt

theorem npz (z : ℤ) (d : ℕ) (h2 : 2 ≤ d) (hlt : d < z.natAbs) (hd : z.natAbs % d = 0) :
    ¬ z.natAbs.Prime := np _ d h2 hlt hd

set_option maxRecDepth 20000 in
theorem prime_q2 : Nat.Prime 4048546770745181891 := by
  refine lucas_primality _ (2 : ZMod 4048546770745181891) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 4048546770745181891 - 1 = 2 * (5 * (2731 * (3398363 * (43622213)))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p2731 : Nat.Prime 2731 := by norm_num
  have p3398363 : Nat.Prime 3398363 := by norm_num
  have p43622213 : Nat.Prime 43622213 := by norm_num
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p5 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2731 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p3398363 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p43622213 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_P : Nat.Prime 2787593149816327892691964784081045188361473 := by
  refine lucas_primality _ (15 : ZMod 2787593149816327892691964784081045188361473) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 2787593149816327892691964784081045188361473 - 1 = 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (3 * (47 * (10639 * (6082283 * (294783871 * (4048546770745181891))))))))))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p47 : Nat.Prime 47 := by norm_num
  have p10639 : Nat.Prime 10639 := by norm_num
  have p6082283 : Nat.Prime 6082283 := by norm_num
  have p294783871 : Nat.Prime 294783871 := by norm_num
  have p4048546770745181891 : Nat.Prime 4048546770745181891 := prime_q2
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p3 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p47 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p10639 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p6082283 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p294783871 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p4048546770745181891 h]; norm_num; reduce_mod_char; decide

theorem small_cases : ∀ n : ℕ, n < 141 →
    ¬ (113921 + 2 ^ n).Prime ∧ ¬ ((113921 : ℤ) - 2 ^ n).natAbs.Prime := by
  intro n hn
  interval_cases n
  · exact ⟨np _ 2 (by norm_num) (by decide) (by decide), npz _ 2 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 37 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 59 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 41 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 19 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 383 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 139 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 19 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 181 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 31 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 971 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 233 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 31 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 29 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 307 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 41 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 877 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 31 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 59 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 67 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 334699 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 293 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 37 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 4423 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 23 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 47 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 19 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 41 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 31 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 2311 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 31 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 131315490307 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 1051 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 89 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 103 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 31 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 197 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 19 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 245397982983091 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 41 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 13 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 5749 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 11 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 4422961 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 7 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 17 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 11 (by norm_num) (by decide) (by decide), npz _ 3 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨np _ 3 (by norm_num) (by decide) (by decide), npz _ 5 (by norm_num) (by decide) (by decide)⟩

end CS1975Ex

theorem solution :
    (113921 + 2 ^ 141).Prime ∧
      ∀ n : ℕ, n < 141 → ¬ (113921 + 2 ^ n).Prime ∧ ¬ ((113921 : ℤ) - 2 ^ n).natAbs.Prime := by
  refine ⟨?_, CS1975Ex.small_cases⟩
  have h : (113921 + 2 ^ 141 : ℕ) = 2787593149816327892691964784081045188361473 := by norm_num
  rw [h]; exact CS1975Ex.prime_P

