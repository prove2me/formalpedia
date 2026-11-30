-- Prove2me | Theorems.hex_1b.hex_a0.Thm_QseriesFormalization_Ch10_prime_not_dvd_b_of_norm_eq_neg_prime
-- name    : QseriesFormalization.Ch10.prime_not_dvd_b_of_norm_eq_neg_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:22:36.707166+00:00
-- url     : https://prove2.me/theorems/1ba013fd-33b9-5427-bef7-d2d8cec35305
-- title:
--   Ch10: prime not dvd b of norm eq neg prime
-- statement:
--   The Ch10 construction uses the prime not dvd b of norm eq neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L46-L74
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L46-L74

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_not_dvd_b_of_norm_eq_neg_prime
    {p : Nat} (hp : Nat.Prime p) {x : PhiInt}
    (hx : PhiInt.norm x = -(p : Int)) :
    ¬ (p : Int) ∣ x.b := by sorry
