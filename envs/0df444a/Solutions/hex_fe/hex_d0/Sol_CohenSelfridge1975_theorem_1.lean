-- Prove2me | solution 1 for CohenSelfridge1975.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T12:45:54.538189+00:00
-- url     : https://prove2.me/submissions/f77122dd-b84c-40b0-b85b-06cf75e57b71

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.IsPrimePow

namespace CS1975Work

theorem dvd_or {q a b : ℕ} (hq : q.Prime) (h : q ∣ a * b) : q ∣ a ∨ q ∣ b :=
  (Nat.Prime.dvd_mul hq).1 h

theorem eq_of_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).1 h

set_option maxRecDepth 20000 in
theorem prime_q1 : Nat.Prime 90101681149415123 := by
  refine lucas_primality _ (2 : ZMod 90101681149415123) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 90101681149415123 - 1 = 2 * (11 * (17 * (214499 * (1123145497)))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p214499 : Nat.Prime 214499 := by norm_num
  have p1123145497 : Nat.Prime 1123145497 := by norm_num
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p11 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p17 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p214499 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p1123145497 h]; norm_num; reduce_mod_char; decide

theorem prime_N : Nat.Prime 47867742232066880047611079 := by
  refine lucas_primality _ (3 : ZMod 47867742232066880047611079) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 47867742232066880047611079 - 1 = 2 * (3 * (7 * (7 * (29 * (62311 * (90101681149415123)))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p29 : Nat.Prime 29 := by norm_num
  have p62311 : Nat.Prime 62311 := by norm_num
  have p90101681149415123 : Nat.Prime 90101681149415123 := prime_q1
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p3 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p7 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p7 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p29 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p62311 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p90101681149415123 h]; norm_num; reduce_mod_char; decide

end CS1975Work


namespace CS1975Work

/-- `d = 2 · 3·5·7·11·13·17·19·31·37·41·61·73·97·109·151·241·257·331`. -/
abbrev d : ℕ := 66483084961588510124010691590
/-- The residue, equal to the number of the Corollary. -/
abbrev r : ℕ := 47867742232066880047611079

abbrev sumPrimes : List ℕ := [3, 5, 17, 13, 97, 257, 241]
abbrev diffPrimes : List ℕ := [3, 7, 109, 37, 19, 73, 331, 41, 61, 31, 11, 151]

set_option exponentiation.threshold 1000 in
theorem D_dvd : 33241542480794255062005345795 ∣ 2 ^ 720 - 1 := by norm_num

theorem pow_add_720 (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j + 720) ≡ 2 ^ j [MOD d] := by
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ 720 = u + 1 := ⟨2 ^ 720 - 1, by have := @Nat.one_le_two_pow 720; omega⟩
  have hD : 33241542480794255062005345795 ∣ u := by
    have := D_dvd; rw [hu] at this; simpa using this
  have h2 : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  have hd : d ∣ 2 ^ j * u := by
    have := mul_dvd_mul h2 hD
    simpa [d] using this
  have e : 2 ^ (j + 720) = 2 ^ j + 2 ^ j * u := by rw [pow_add, hu]; ring
  rw [e]
  exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hd)).symm

theorem pow_reduce (k : ℕ) : ∃ s : ℕ, s ≤ 720 ∧ 2 ^ k ≡ 2 ^ s [MOD d] := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 720
    · exact ⟨k, hk, rfl⟩
    · obtain ⟨s, hs, hpow⟩ := ih (k - 720) (by omega)
      refine ⟨s, hs, ?_⟩
      have := pow_add_720 (k - 720) (by omega)
      rw [show k - 720 + 720 = k by omega] at this
      exact this.trans hpow

/-- The finite check, as a Boolean computation over `s ≤ 720`. -/
def goodAt (s : ℕ) : Bool :=
  sumPrimes.any (fun q => (r + 2 ^ s) % q == 0) &&
  diffPrimes.any (fun q => 2 ^ s % q == r % q && (2 ^ s + q) % d != r % d &&
    (r + q) % d != 2 ^ s % d)

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
theorem goodAt_all : (List.range 721).all goodAt = true := by decide

set_option exponentiation.threshold 1000 in
theorem good (s : ℕ) (hs : s ≤ 720) :
    (∃ q ∈ sumPrimes, (r + 2 ^ s) % q = 0) ∧
    ∃ q ∈ diffPrimes, 2 ^ s % q = r % q ∧ (2 ^ s + q) % d ≠ r % d ∧ (r + q) % d ≠ 2 ^ s % d := by
  have h := List.all_eq_true.1 goodAt_all s (List.mem_range.2 (by omega))
  simp only [goodAt, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨q, hq, h0⟩, ⟨q', hq', ⟨h1, h2⟩, h3⟩⟩ := h
  exact ⟨⟨q, hq, h0⟩, ⟨q', hq', h1, h2, h3⟩⟩

theorem sum_prime_facts {q : ℕ} (hq : q ∈ sumPrimes) : q.Prime ∧ q ∣ d ∧ q < r := by
  simp only [sumPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem diff_prime_facts {q : ℕ} (hq : q ∈ diffPrimes) : q.Prime ∧ q ∣ d := by
  simp only [diffPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Every `x ≡ r (mod d)` with `x ≥ r` avoids the three forms. -/
theorem avoid (x : ℕ) (hx : x % d = r % d) (hxr : r ≤ x) (n p : ℕ) (hp : p.Prime) :
    x ≠ 2 ^ n + p ∧ x + 2 ^ n ≠ p ∧ x + p ≠ 2 ^ n := by
  obtain ⟨s, hs, hpow⟩ := pow_reduce n
  obtain ⟨⟨q, hqS, hq0⟩, ⟨q', hqD, hq1, hq2, hq3⟩⟩ := good s hs
  have hxd : x ≡ r [MOD d] := hx
  refine ⟨?_, ?_, ?_⟩
  · -- `x = 2^n + p`: then `q' ∣ p`, so `p = q'`, contradiction mod `d`
    intro heq
    obtain ⟨hq'P, hq'd⟩ := diff_prime_facts hqD
    have h1 : 2 ^ n + p ≡ 2 ^ n + 0 [MOD q'] := by
      rw [← heq, add_zero]
      exact (hxd.of_dvd hq'd).trans ((show r ≡ 2 ^ s [MOD q'] from hq1.symm).trans
        (hpow.of_dvd hq'd).symm)
    have hdv : q' ∣ p := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h1)
    have hpq : p = q' := ((Nat.prime_dvd_prime_iff_eq hq'P hp).1 hdv).symm
    subst hpq
    exact hq2 ((hpow.symm.add_right p).trans (heq ▸ hxd))
  · -- `x + 2^n = p`: `q ∣ x + 2^n`, and `x + 2^n > q`
    intro heq
    obtain ⟨hqP, hqd, hqr⟩ := sum_prime_facts hqS
    have h1 : x + 2 ^ n ≡ r + 2 ^ s [MOD q] := (hxd.of_dvd hqd).add (hpow.of_dvd hqd)
    have hdv : q ∣ x + 2 ^ n := Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2
      (Nat.dvd_of_mod_eq_zero hq0)))
    rw [heq] at hdv
    have := (Nat.prime_dvd_prime_iff_eq hqP hp).1 hdv
    have : 2 ^ n ≥ 1 := Nat.one_le_two_pow
    omega
  · -- `x + p = 2^n`: then `q' ∣ p`, so `p = q'`, contradiction mod `d`
    intro heq
    obtain ⟨hq'P, hq'd⟩ := diff_prime_facts hqD
    have h1 : x + p ≡ x + 0 [MOD q'] := by
      rw [heq, add_zero]
      exact (hpow.of_dvd hq'd).trans ((show 2 ^ s ≡ r [MOD q'] from hq1).trans
        (hxd.of_dvd hq'd).symm)
    have hdv : q' ∣ p := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h1)
    have hpq : p = q' := ((Nat.prime_dvd_prime_iff_eq hq'P hp).1 hdv).symm
    subst hpq
    have : r + p ≡ 2 ^ s [MOD d] := (hxd.symm.add_right p).trans (heq ▸ hpow)
    exact hq3 this

end CS1975Work

open CS1975Work

theorem solution :
    ∃ a d : ℕ, 0 < d ∧ (∀ m : ℕ, Odd (a + d * m)) ∧
      ∀ m n p : ℕ, p.Prime →
        a + d * m ≠ 2 ^ n + p ∧ a + d * m + 2 ^ n ≠ p ∧ a + d * m + p ≠ 2 ^ n := by
  refine ⟨r, d, by norm_num, fun m => ?_, fun m n p hp =>
    avoid (r + d * m) (by rw [Nat.add_mul_mod_self_left]) (by omega) n p hp⟩
  exact Odd.add_even (by decide) (Even.mul_right (by decide) m)
