-- Prove2me | Theorems.hex_35.hex_78.Thm_QseriesFormalization_Ch10_normLine_cases_of_norm_eq_neg_prime
-- name    : QseriesFormalization.Ch10.normLine_cases_of_norm_eq_neg_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:15:14.646603+00:00
-- url     : https://prove2.me/theorems/35786c59-fccd-5588-a5af-268cffe80d8d
-- title:
--   Ch10: norm Line cases of norm eq neg prime
-- statement:
--   An element of norm `-p` lies on one of the two norm-zero lines modulo p.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L51-L62
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L51-L62

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.normLine_cases_of_norm_eq_neg_prime
    {p : Nat} (hp : Nat.Prime p) {t : ZMod p}
    (ht : (5 : ZMod p) = t ^ 2) {x : PhiInt}
    (hnorm : PhiInt.norm x = -(p : Int)) :
    normLineMinus p t x = 0 ∨ normLinePlus p t x = 0 := by sorry
