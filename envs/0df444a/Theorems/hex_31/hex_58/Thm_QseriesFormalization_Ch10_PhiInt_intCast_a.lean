-- Prove2me | Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
-- name    : QseriesFormalization.Ch10.PhiInt.intCast_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:28:01.439949+00:00
-- url     : https://prove2.me/theorems/3158e912-6a90-57af-8e96-e2b928443914
-- title:
--   Phi Int: int Cast a
-- statement:
--   The Phi Int construction uses the int Cast a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L18-L18
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L18-L18

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PhiInt.intCast_a (n : Int) : ((n : PhiInt).a) = n := by sorry

attribute [defeq] QseriesFormalization.Ch10.PhiInt.intCast_a
