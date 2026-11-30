-- Prove2me | Theorems.hex_36.hex_52.Thm_QseriesFormalization_Ch10_exists_norm_one_quotient_of_mul_star_mod_eq_zero
-- name    : QseriesFormalization.Ch10.exists_norm_one_quotient_of_mul_star_mod_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:17:02.741346+00:00
-- url     : https://prove2.me/theorems/3652582a-234a-555e-8510-5e77bbe008e2
-- title:
--   Ch10: exists norm one quotient of mul star mod eq zero
-- statement:
--   Coefficientwise divisibility of `y * star x` yields an integral norm-one
--   quotient taking `x` to `y`.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L187-L231
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L187-L231

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.exists_norm_one_quotient_of_mul_star_mod_eq_zero
    {p : Nat} (hp : Nat.Prime p) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int))
    (hmod : (((y * PhiInt.star x).a : Int) : ZMod p) = 0 ∧
      (((y * PhiInt.star x).b : Int) : ZMod p) = 0) :
    ∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * x := by sorry
