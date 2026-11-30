-- Prove2me | Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
-- name    : QseriesFormalization.Ch10.PhiInt.mul_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:56:50.621771+00:00
-- url     : https://prove2.me/theorems/06edb0cb-f0c4-5449-8b1c-46e61f176b37
-- title:
--   Phi Int: mul b
-- statement:
--   The Phi Int construction uses the mul b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L56-L56
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L56-L56

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.mul_b (x y : PhiInt) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := by sorry

attribute [defeq] QseriesFormalization.Ch10.PhiInt.mul_b
