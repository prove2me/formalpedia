-- Prove2me | Theorems.hex_19.hex_8a.Thm_QseriesFormalization_Ch10_prime_not_dvd_detPhi_star
-- name    : QseriesFormalization.Ch10.prime_not_dvd_detPhi_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:22:44.658759+00:00
-- url     : https://prove2.me/theorems/198a6be5-6f84-545e-9ac9-7d268c4d7ee8
-- title:
--   Ch10: prime not dvd det Phi star
-- statement:
--   The Ch10 construction uses the prime not dvd det Phi star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L76-L100
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L76-L100

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_not_dvd_detPhi_star
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hx : PhiInt.norm x = -(p : Int)) :
    ¬ (p : Int) ∣ detPhi x (PhiInt.star x) := by sorry
