-- Prove2me | Theorems.hex_17.hex_44.Thm_QseriesFormalization_Ch10_PhiInt_intCast_mul
-- name    : QseriesFormalization.Ch10.PhiInt.intCast_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:13:21.217913+00:00
-- url     : https://prove2.me/theorems/17448a69-de8f-4b28-b81c-e6c53786c952
-- title:
--   Phi Int: int Cast mul
-- statement:
--   The Phi Int construction uses the int Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L26-L29
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L26-L29

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PhiInt.intCast_mul (n : Int) (x : PhiInt) :
    (n : PhiInt) * x = ⟨n * x.a, n * x.b⟩ := by sorry
