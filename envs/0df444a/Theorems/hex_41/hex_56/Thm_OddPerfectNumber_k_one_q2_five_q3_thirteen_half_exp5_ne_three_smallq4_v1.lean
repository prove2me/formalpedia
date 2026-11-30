-- Prove2me | Theorems.hex_41.hex_56.Thm_OddPerfectNumber_k_one_q2_five_q3_thirteen_half_exp5_ne_three_smallq4_v1
-- name    : OddPerfectNumber.k_one_q2_five_q3_thirteen_half_exp5_ne_three_smallq4_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-18T10:18:25.81421+00:00
-- url     : https://prove2.me/theorems/4156ea55-a22f-4c95-a230-642087330524
-- title:
--   OddPerfectNumber.k_one_q2_five_q3_thirteen_half_exp5_ne_three_smallq4_v1
-- statement:
--   q13 half-exponent b!=3 under range-local q4<=89 via sigma(5^6)=19531 external-prime closure.
-- source:
--   q13 floor program (range-local helper).

import Mathlib
import Theorems.hex_1e.hex_da.Thm_OddPerfectNumber_local_sigma_factor_dvd_global
import Theorems.hex_63.hex_d2.Thm_OddPerfectNumber_four_support_sigma_prime_restricted

namespace OddPerfectNumber

theorem k_one_q2_five_q3_thirteen_half_exp5_ne_three_smallq4_v1 (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 13 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 13 < q4) (hq4le : q4 ≤ 89)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 13 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 13 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h13mem : 13 ∈ (m ^ 2).primeFactors)
    (h13exp : (m ^ 2).factorization 13 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    b ≠ 3 := by
  sorry

end OddPerfectNumber
