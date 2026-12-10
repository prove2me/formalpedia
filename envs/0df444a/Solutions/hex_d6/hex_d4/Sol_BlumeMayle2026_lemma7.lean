-- Prove2me | solution 1 for BlumeMayle2026.lemma7
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:32:42.983255+00:00
-- url     : https://prove2.me/submissions/5e969d68-2e9a-44b0-a9bb-802c47c398c9

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

open BlumeMayle2026 ArithmeticFunction

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem sigma_dvd_of_dvd {n a : ℕ} (hn : Squarefree n) (ha : a ∣ n) : sigma 1 a ∣ sigma 1 n := by
  obtain ⟨k, rfl⟩ := ha
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.squarefree_mul_iff.1 hn).1]
  exact dvd_mul_right _ _

/-- Two odd prime factors `p`, `q`: one of `p ± 1` is divisible by 4 and `q ± 1` are even. -/
theorem eight_dvd_totient_or_sigma {m : ℕ} (hm : Squarefree m) (h : 2 ≤ numOddPrimeFactors m) :
    8 ∣ m.totient ∨ 8 ∣ sigma 1 m := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp hq
  obtain ⟨⟨hp, hpm, -⟩, hp2⟩ := hp
  obtain ⟨⟨hq, hqm, -⟩, hq2⟩ := hq
  have c := (Nat.coprime_primes hp hq).2 hpq
  have hd := c.mul_dvd_of_dvd_of_dvd hpm hqm
  have h4 : 4 ∣ p - 1 ∨ 4 ∣ p + 1 := by obtain ⟨a, rfl⟩ := hp.odd_of_ne_two hp2; omega
  refine h4.imp (fun h4 => dvd_trans ?_ (Nat.totient_dvd_of_dvd hd))
    fun h4 => dvd_trans ?_ (sigma_dvd_of_dvd hm hd)
  · rw [Nat.totient_mul c, Nat.totient_prime hp, Nat.totient_prime hq]
    exact mul_dvd_mul h4 (hq.even_sub_one hq2).two_dvd
  · rw [isMultiplicative_sigma.map_mul_of_coprime c, sigma_one_apply, sigma_one_apply,
      hp.sum_divisors, hq.sum_divisors]
    exact mul_dvd_mul h4 (hq.odd_of_ne_two hq2).add_one.two_dvd

/-- Three odd prime factors `p`, `q`, `r`: each of `p ± 1`, `q ± 1`, `r ± 1` is even. -/
theorem eight_dvd_totient_and_sigma {m : ℕ} (hm : Squarefree m) (h : 3 ≤ numOddPrimeFactors m) :
    8 ∣ m.totient ∧ 8 ∣ sigma 1 m := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 h
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp hq hr
  obtain ⟨⟨hp, hpm, -⟩, hp2⟩ := hp
  obtain ⟨⟨hq, hqm, -⟩, hq2⟩ := hq
  obtain ⟨⟨hr, hrm, -⟩, hr2⟩ := hr
  have c := (Nat.coprime_primes hp hq).2 hpq
  have c' := ((Nat.coprime_primes hp hr).2 hpr).mul_left ((Nat.coprime_primes hq hr).2 hqr)
  have hd := c'.mul_dvd_of_dvd_of_dvd (c.mul_dvd_of_dvd_of_dvd hpm hqm) hrm
  refine ⟨dvd_trans ?_ (Nat.totient_dvd_of_dvd hd), dvd_trans ?_ (sigma_dvd_of_dvd hm hd)⟩
  · rw [Nat.totient_mul c', Nat.totient_mul c, Nat.totient_prime hp, Nat.totient_prime hq,
      Nat.totient_prime hr]
    exact mul_dvd_mul (mul_dvd_mul (hp.even_sub_one hp2).two_dvd (hq.even_sub_one hq2).two_dvd)
      (hr.even_sub_one hr2).two_dvd
  · rw [isMultiplicative_sigma.map_mul_of_coprime c', isMultiplicative_sigma.map_mul_of_coprime c]
    simp only [sigma_one_apply, hp.sum_divisors, hq.sum_divisors, hr.sum_divisors]
    exact mul_dvd_mul (mul_dvd_mul (hp.odd_of_ne_two hp2).add_one.two_dvd
      (hq.odd_of_ne_two hq2).add_one.two_dvd) (hr.odd_of_ne_two hr2).add_one.two_dvd

theorem solution (n h : ℕ) (_hh : 0 < h) (hn : Squarefree n) (hnh : Squarefree (n + h))
    (hj : Jump n h) (h2n : 2 ≤ numOddPrimeFactors n) (h2nh : 2 ≤ numOddPrimeFactors (n + h))
    (h3 : 3 ≤ numOddPrimeFactors n ∨ 3 ≤ numOddPrimeFactors (n + h)) : 8 ∣ h := by
  obtain ⟨j1, j2⟩ := hj
  rcases h3 with h3 | h3
  · have := eight_dvd_totient_and_sigma hn h3
    have := eight_dvd_totient_or_sigma hnh h2nh
    omega
  · have := eight_dvd_totient_and_sigma hnh h3
    have := eight_dvd_totient_or_sigma hn h2n
    omega
