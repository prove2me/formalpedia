-- Prove2me | Theorems.hex_10.hex_57.Thm_QseriesFormalization_Ch10_PhiInt_mul_intCast
-- name    : QseriesFormalization.Ch10.PhiInt.mul_intCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:49:11.72735+00:00
-- url     : https://prove2.me/theorems/105749ee-8dff-5cf2-b83f-f2d40759be74
-- title:
--   Phi Int: mul int Cast
-- statement:
--   The Phi Int construction uses the mul int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L21-L24
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L21-L24

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PhiInt.mul_intCast (x : PhiInt) (n : Int) :
    x * (n : PhiInt) = ⟨x.a * n, x.b * n⟩ := by sorry
