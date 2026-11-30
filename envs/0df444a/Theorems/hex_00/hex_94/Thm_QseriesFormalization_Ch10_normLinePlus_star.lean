-- Prove2me | Theorems.hex_00.hex_94.Thm_QseriesFormalization_Ch10_normLinePlus_star
-- name    : QseriesFormalization.Ch10.normLinePlus_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:05.972844+00:00
-- url     : https://prove2.me/theorems/009496d7-128c-5892-a449-85b6cb628cba
-- title:
--   Ch10: norm Line Plus star
-- statement:
--   The Ch10 construction uses the norm Line Plus star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L69-L72
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L69-L72

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.normLinePlus_star (p : Nat) (t : ZMod p) (x : PhiInt) :
    normLinePlus p t (PhiInt.star x) = normLineMinus p t x := by sorry
