-- Prove2me | Theorems.hex_3a.hex_07.Thm_QseriesFormalization_Ch10_four_mul_abs_normForm_le_five_mul_sq
-- name    : QseriesFormalization.Ch10.four_mul_abs_normForm_le_five_mul_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:27:53.503503+00:00
-- url     : https://prove2.me/theorems/3a076e6b-bf64-55f7-9a1e-8047be7babad
-- title:
--   Ch10: four mul abs norm Form le five mul sq
-- statement:
--   Completing the square bounds the discriminant-five norm on a square box.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L35-L58
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L35-L58

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.four_mul_abs_normForm_le_five_mul_sq
    {x y m : Int} (hx : |x| ≤ m) (hy : |y| ≤ m) :
    4 * |x ^ 2 + x * y - y ^ 2| ≤ 5 * m ^ 2 := by sorry
