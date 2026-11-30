-- Prove2me | Theorems.hex_21.hex_65.Thm_QseriesFormalization_Ch10_norm_epsMul
-- name    : QseriesFormalization.Ch10.norm_epsMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:51:08.075979+00:00
-- url     : https://prove2.me/theorems/21659a71-2635-509b-9e97-0ca90ee3fdda
-- title:
--   Ch10: norm eps Mul
-- statement:
--   The Ch10 construction uses the norm eps Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L48-L49
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L48-L49

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.norm_epsMul (x : PhiInt) : PhiInt.norm (epsMul x) = PhiInt.norm x := by sorry
