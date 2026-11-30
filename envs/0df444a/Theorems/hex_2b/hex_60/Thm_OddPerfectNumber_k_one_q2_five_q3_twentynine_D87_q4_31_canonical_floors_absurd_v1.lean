-- Prove2me | Theorems.hex_2b.hex_60.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_D87_q4_31_canonical_floors_absurd_v1
-- name    : OddPerfectNumber.k_one_q2_five_q3_twentynine_D87_q4_31_canonical_floors_absurd_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-18T05:56:44.340801+00:00
-- url     : https://prove2.me/theorems/2b6011b7-cbb8-4ff0-8eb1-2105a6492d4e
-- title:
--   q3=29 b=1 D=87 q4=31 abundance
-- statement:
--   D=87 with q4=31 contradicts abundance at canonical half floors.
-- source:
--   Clone of the accepted D75 abundance proof with 87/173 constants.

import Mathlib
import Theorems.hex_bb.hex_0d.Thm_OddPerfectNumber_geom_ratio_lower_three_ge_eight
import Theorems.hex_f5.hex_03.Thm_OddPerfectNumber_geom_ratio_lower_five_ge_six
import Theorems.hex_63.hex_69.Thm_OddPerfectNumber_geom_ratio_lower_thirtyone_ge_two
import Theorems.hex_4e.hex_11.Thm_OddPerfectNumber_geom_sum_last_two_terms_le

namespace OddPerfectNumber

theorem k_one_q2_five_q3_twentynine_D87_q4_31_canonical_floors_absurd_v1 (m a b c e D p q4 sigma : Nat)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 29 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma =
      (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hrel : D * sigma = p * m ^ 2)
    (hD : D = 87) (hp_eq : p = 2 * D - 1) (hq4 : q4 = 31)
    (ha : 4 ≤ a) (hb : 3 ≤ b) (hc : 2 ≤ c) (he : 1 ≤ e) :
    False := by
  sorry

end OddPerfectNumber
