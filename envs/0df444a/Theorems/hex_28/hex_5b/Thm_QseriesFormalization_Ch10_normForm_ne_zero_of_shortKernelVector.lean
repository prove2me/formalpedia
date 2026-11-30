-- Prove2me | Theorems.hex_28.hex_5b.Thm_QseriesFormalization_Ch10_normForm_ne_zero_of_shortKernelVector
-- name    : QseriesFormalization.Ch10.normForm_ne_zero_of_shortKernelVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:35:48.612462+00:00
-- url     : https://prove2.me/theorems/285b15e8-6fcf-52d0-9e3f-18f720037208
-- title:
--   Ch10: norm Form ne zero of short Kernel Vector
-- statement:
--   The short vector is genuinely nonzero, hence so is its norm.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L175-L191
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L175-L191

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

theorem QseriesFormalization.Ch10.normForm_ne_zero_of_shortKernelVector
    {p : Nat} {t : ZMod p} (v : ShortKernelVector p t) :
    v.x ^ 2 + v.x * v.y - v.y ^ 2 ≠ 0 := by sorry
