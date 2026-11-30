-- Prove2me | Theorems.hex_01.hex_c9.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp_lower_bounds_q4gt127_v2
-- name    : OddPerfectNumber.k_one_q2_five_q3_nineteen_exp_lower_bounds_q4gt127_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-14T05:51:19.220732+00:00
-- url     : https://prove2.me/theorems/01c9a2f6-8437-44e4-9bb4-737cd171f24a
-- title:
--   Both nonspecial exponents have lower bounds when q4 exceeds 127
-- statement:
--   In the canonical q2=5, q3=19 branch with q4>127, the 5-component exponent is at least six and the 19-component exponent is at least four.

import Mathlib
import Theorems.hex_dc.hex_97.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp5_ge_six_q4gt71
import Theorems.hex_27.hex_b5.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_exp19_ge_four_q4gt127

namespace OddPerfectNumber

theorem k_one_q2_five_q3_nineteen_exp_lower_bounds_q4gt127_v2 (p m d q4 c : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 19 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 127 < q4)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5pos : 0 < (m ^ 2).factorization 5)
    (h5even : Even ((m ^ 2).factorization 5))
    (h19mem : 19 ∈ (m ^ 2).primeFactors)
    (h19exp : (m ^ 2).factorization 19 = c)
    (h19pos : 0 < (m ^ 2).factorization 19)
    (h19even : Even ((m ^ 2).factorization 19)) :
    6 ≤ (m ^ 2).factorization 5 ∧ 4 ≤ (m ^ 2).factorization 19 := by
  sorry

end OddPerfectNumber
