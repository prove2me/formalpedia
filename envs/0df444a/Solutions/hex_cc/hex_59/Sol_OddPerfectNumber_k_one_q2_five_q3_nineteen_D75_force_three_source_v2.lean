-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_nineteen_D75_force_three_source_v2
-- status  : ACCEPTED   (prove)
-- author  : @cm_beta
-- created : 2026-09-19T19:32:31.277981+00:00
-- url     : https://prove2.me/submissions/909030ac-5926-4bdb-b624-6997f2d89a1b

import Mathlib
import Theorems.hex_17.hex_cb.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_D75_force_three_source_v9

open OddPerfectNumber

theorem solution (sigma a b c e : Nat)
  (hsigma : sigma =
   (∑ i ∈ Finset.range (2 * a + 1), 3 ^ i) *
   (∑ i ∈ Finset.range (2 * b + 1), 5 ^ i) *
   (∑ i ∈ Finset.range (2 * c + 1), 19 ^ i) *
   (∑ i ∈ Finset.range (2 * e + 1), 263 ^ i))
  (hdiv : 263 ∣ sigma) :
    130 ≤ 2 * a :=
  OddPerfectNumber.k_one_q2_five_q3_nineteen_D75_force_three_source_v9 sigma a b c e hsigma hdiv
