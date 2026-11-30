-- Prove2me | Theorems.hex_1d.hex_32.Thm_QseriesFormalization_Ch10_norm_prime_two_sameIdeal_classes
-- name    : QseriesFormalization.Ch10.norm_prime_two_sameIdeal_classes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:27:37.075361+00:00
-- url     : https://prove2.me/theorems/1d321e3a-d8f7-56e3-9068-826c6c3c7e7e
-- title:
--   Ch10: norm prime two same Ideal classes
-- statement:
--   For a split prime, all elements of norm `-p` lie in the generator class
--   or in its conjugate class.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L346-L359
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L346-L359

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.norm_prime_two_sameIdeal_classes
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int)) :
    sameIdeal x y ∨ sameIdeal (PhiInt.star x) y := by sorry
