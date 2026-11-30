-- Prove2me | Theorems.hex_04.hex_37.Thm_QseriesFormalization_Ch10_prime_dvd_normForm_of_shortKernelVector
-- name    : QseriesFormalization.Ch10.prime_dvd_normForm_of_shortKernelVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:36:03.827368+00:00
-- url     : https://prove2.me/theorems/04373e87-fcd3-4fa9-b170-9b5ba49f8a6f
-- title:
--   Ch10: prime dvd norm Form of short Kernel Vector
-- statement:
--   The short modular kernel vector has norm divisible by the prime.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L132-L172
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L132-L172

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

theorem QseriesFormalization.Ch10.prime_dvd_normForm_of_shortKernelVector
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2)
    (v : ShortKernelVector p t) :
    (p : Int) ∣ v.x ^ 2 + v.x * v.y - v.y ^ 2 := by sorry
