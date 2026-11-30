-- Prove2me | Theorems.hex_11.hex_01.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_half_exp5_ne_one_v1
-- name    : OddPerfectNumber.k_one_q2_five_q3_twentynine_half_exp5_ne_one_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-18T01:10:26.009775+00:00
-- url     : https://prove2.me/theorems/110141e6-d8cc-4eae-b4ec-171530f2f68c
-- title:
--   q3=29 half-exponent b != 1
-- statement:
--   In the canonical q3=29 four-support coordinates with positive half-exponents, the 5-component half-exponent is not 1.
-- source:
--   Canonical q3=29 floor adapter. Half-exponent convention: full exponents are 2*a etc. Composes the accepted b=1 forces q4=31 theorem with a finite q4=31 contradiction; no doubled floors assumed.

import Mathlib

namespace OddPerfectNumber

theorem k_one_q2_five_q3_twentynine_half_exp5_ne_one_v1 (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 29 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 29 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 29 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h29mem : 29 ∈ (m ^ 2).primeFactors)
    (h29exp : (m ^ 2).factorization 29 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    b ≠ 1 := by sorry

end OddPerfectNumber
