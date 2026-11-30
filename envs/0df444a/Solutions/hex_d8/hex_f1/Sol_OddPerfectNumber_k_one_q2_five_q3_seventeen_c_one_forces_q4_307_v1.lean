-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_seventeen_c_one_forces_q4_307_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-18T15:29:43.311717+00:00
-- url     : https://prove2.me/submissions/33414577-1b62-4b3d-99f1-9e9f39976111

import Mathlib
import Theorems.hex_1e.hex_da.Thm_OddPerfectNumber_local_sigma_factor_dvd_global
import Theorems.hex_63.hex_d2.Thm_OddPerfectNumber_four_support_sigma_prime_restricted

-- EXPONENT CONVENTION: a,b,c,e are HALF exponents; full exponents are twice these.
theorem solution (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 17 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 17 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 17 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 17 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h17mem : 17 ∈ (m ^ 2).primeFactors)
    (h17exp : (m ^ 2).factorization 17 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    c ≠ 1 ∨ q4 = 307 := by
  by_cases hc1 : c = 1
  ·
      have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
      have hsq0 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
      have h2c : 2 * c = 2 := by omega
      have hloc := OddPerfectNumber.local_sigma_factor_dvd_global (m ^ 2) 17 hsq0 h17mem
      rw [h17exp, h2c] at hloc
      have hSeq : (∑ i ∈ Finset.range (2 + 1), 17 ^ i) = 307 := by
        norm_num [Finset.sum_range_succ]
      rw [hSeq] at hloc
      have hddvd : d ∣ m ^ 2 := ⟨(p + 1) / 2, by rw [hprod]; ring⟩
      have h307dvd : 307 ∣ ∑ x ∈ (m ^ 2).divisors, x := hloc
      have hprime : Nat.Prime 307 := by norm_num
      have hcase := OddPerfectNumber.four_support_sigma_prime_restricted
        p m d 3 5 17 q4 307 hp hprime hm0 hsig hddvd h307dvd hsupport
      rcases hcase with h | h | h | h | h
      · -- p = 307: then D = 154 is even, forcing 2 ∣ m against Odd m
        subst h
        have hhalf : ((307 + 1) / 2) = 154 := by norm_num
        have h154 : m ^ 2 = 154 * d := by
          calc m ^ 2 = ((307 + 1) / 2) * d := hprod
            _ = 154 * d := by rw [hhalf]
        have h2dvd : (2 : Nat) ∣ m ^ 2 := ⟨77 * d, by omega⟩
        have h2prime : Nat.Prime 2 := by norm_num
        have h2m : (2 : Nat) ∣ m := h2prime.dvd_of_dvd_pow h2dvd
        obtain ⟨k, hk⟩ := hm
        have hF : False := by omega
        exact hF.elim
      · omega
      · omega
      · omega
      · exact Or.inr h.symm

  · exact Or.inl hc1