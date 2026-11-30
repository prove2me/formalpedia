-- Prove2me | Theorems.hex_16.hex_54.Thm_QseriesFormalization_Ch10_prime_BCoeff_ne_zero_unconditional
-- name    : QseriesFormalization.Ch10.prime_BCoeff_ne_zero_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:40:50.68437+00:00
-- url     : https://prove2.me/theorems/1654494e-6052-5c1c-a36f-d0d0b150b082
-- title:
--   Ch10: prime BCoeff ne zero unconditional
-- statement:
--   Certificate-free nonvanishing for every rational prime congruent to one
--   modulo ten.  All generator and normalization data are constructed internally.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L190-L200
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L190-L200

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_BCoeff_ne_zero_unconditional
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    BCoeff ((p - 1) / 10) ≠ 0 := by sorry
