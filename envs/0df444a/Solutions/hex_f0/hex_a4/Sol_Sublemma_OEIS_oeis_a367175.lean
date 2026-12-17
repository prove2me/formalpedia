-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a367175
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:10.555105+00:00
-- url     : https://prove2.me/submissions/d6b96327-01c2-4241-a827-47ed2aa02d7c

import Mathlib
import Definitions.hex_6b.hex_15.Def_Sublemma_Rem_oeis_a367175

set_option autoImplicit false

open Problem

namespace OMA.A367175

open Finset

def s (n : ℕ) := ∑ x ∈ n.primeFactors, x
def sig (n : ℕ) := ∑ x ∈ n.divisors, x

theorem formula (n : ℕ) : Problem.a n = (sig n : ℤ) - 2 * (s n : ℤ) := by
  rw [Problem.a, sig, s, Nat.primeFactors_eq_to_filter_divisors_prime, sum_filter]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> ring

theorem sum_le_prod (S : Finset ℕ) (hS : ∀ x ∈ S, 2 ≤ x) : ∑ x ∈ S, x ≤ ∏ x ∈ S, x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have := hS a (mem_insert_self ..)
    have := ih fun x hx => hS x (mem_insert_of_mem hx)
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have := single_le_sum (fun i _ => Nat.zero_le i) hx
    have := hS x (mem_insert_of_mem hx)
    nlinarith

theorem small_sigma (n : ℕ) (hn : 1 < n) (hd : Problem.a n ∣ (sig n : ℤ)) :
    sig n ≤ 4 * s n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 hn
  have : p ≤ s n := single_le_sum (fun i _ => Nat.zero_le i) hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  rw [formula] at hd
  by_contra!
  have := Int.le_of_dvd (by omega) (dvd_sub hd dvd_rfl)
  omega

theorem cofactor (p q : ℕ) (hp : 11 ≤ p) (hq₁ : 1 ≤ q) (hq₂ : q ≤ 6)
    (hd : (((p + 1) * sig q : ℕ) : ℤ) - 2 * ((p + s q : ℕ) : ℤ) ∣ (((p + 1) * sig q : ℕ) : ℤ)) :
    False := by
  have : s 1 = 0 ∧ s 2 = 2 ∧ s 3 = 3 ∧ s 4 = 2 ∧ s 5 = 5 ∧ s 6 = 5 := by decide +kernel
  interval_cases q <;> simp [sig, Nat.divisors_ofNat, this] at hd <;>
    first
    | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ (-1))) (by omega); omega
    | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ 1)) (by omega); omega
    | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ 2)) (by omega); omega
    | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ 3)) (by omega); omega

theorem finite_check : ∀ i : Fin 69, 0 < i.val →
    (Problem.a i ∣ (sig i : ℤ) ↔ i.val ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ)) := by
  decide +kernel

theorem all (n : ℕ) (hn : 0 < n) :
    Problem.a n ∣ (sig n : ℤ) ↔ n ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ) := by
  by_cases ht : n < 69
  · exact finite_check ⟨n, ht⟩ hn
  refine iff_of_false (fun hd => ?_) (by simp; omega)
  have h4 := small_sigma n (by omega) hd
  have hle : n ≤ sig n := single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self n hn.ne')
  have : n.primeFactors ⊆ {2, 3, 5, 7} := fun p hp => by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases hp11 : p < 11
    · interval_cases p <;> norm_num at *
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
    have hq : q ≠ 0 := by rintro rfl; simp at hn
    have hsq : s q ≤ q := (sum_le_prod _ fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
    have hS : s (p * q) ≤ p + s q := by
      rw [s, s, Nat.primeFactors_mul pp.ne_zero hq, pp.primeFactors]
      by_cases hl : p ∈ q.primeFactors <;> simp [hl]
    have hq6 : q ≤ 6 := by nlinarith
    have nd : ¬p ∣ q := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [formula, show s (p * q) = p + s q by
      rw [s, s, Nat.primeFactors_mul pp.ne_zero hq, pp.primeFactors]
      simp [sum_insert fun h => nd (Nat.dvd_of_mem_primeFactors h)],
      show sig (p * q) = (p + 1) * sig q by
      rw [sig, sig, (pp.coprime_iff_not_dvd.2 nd).sum_divisors_mul, pp.divisors]
      simp [pp.ne_one.symm, add_comm]] at hd
    exact (cofactor p q (by omega) (by omega) hq6 (by exact_mod_cast hd)).elim
  have := (sum_le_sum_of_subset this).trans (by decide : ∑ x ∈ ({2, 3, 5, 7} : Finset ℕ), x ≤ 17)
  have : s n ≤ 17 := this
  omega

end OMA.A367175

theorem solution :
    ∀ k : ℕ, 0 < k →
      (a k ∣ ((∑ d ∈ k.divisors, d : ℕ) : ℤ) ↔ k ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ)) := OMA.A367175.all
