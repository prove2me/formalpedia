-- Prove2me | Theorems.hex_35.hex_32.Thm_QseriesFormalization_Ch10_epsNatMul_eq_pow_mul
-- name    : QseriesFormalization.Ch10.epsNatMul_eq_pow_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:38.15142+00:00
-- url     : https://prove2.me/theorems/35321793-9260-5045-bde1-8b0f48d4f0ee
-- title:
--   Ch10: eps Nat Mul eq pow mul
-- statement:
--   The Ch10 construction uses the eps Nat Mul eq pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L240-L247
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L240-L247

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsNatMul_eq_pow_mul (n : Nat) (x : PhiInt) :
    epsNatMul n x = (((epsUnit ^ n : PhiIntˣ) : PhiInt) * x) := by sorry
