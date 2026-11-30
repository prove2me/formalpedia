-- Prove2me | Theorems.hex_2f.hex_b5.Thm_QseriesFormalization_Ch10_mul_star_mod_eq_zero_of_same_normLine
-- name    : QseriesFormalization.Ch10.mul_star_mod_eq_zero_of_same_normLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:34.310128+00:00
-- url     : https://prove2.me/theorems/2fb5dcae-cc31-5b21-b9ba-a27f4b2d6585
-- title:
--   Ch10: mul star mod eq zero of same norm Line
-- statement:
--   On either fixed norm line, `y * star x` vanishes coefficientwise modulo p.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L97-L183
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L97-L183

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.mul_star_mod_eq_zero_of_same_normLine
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hline :
      (normLineMinus p t x = 0 ∧ normLineMinus p t y = 0) ∨
      (normLinePlus p t x = 0 ∧ normLinePlus p t y = 0)) :
    (((y * PhiInt.star x).a : Int) : ZMod p) = 0 ∧
      (((y * PhiInt.star x).b : Int) : ZMod p) = 0 := by sorry
