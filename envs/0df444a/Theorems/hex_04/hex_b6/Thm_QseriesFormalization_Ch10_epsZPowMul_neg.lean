-- Prove2me | Theorems.hex_04.hex_b6.Thm_QseriesFormalization_Ch10_epsZPowMul_neg
-- name    : QseriesFormalization.Ch10.epsZPowMul_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:55:53.452032+00:00
-- url     : https://prove2.me/theorems/04b6fe77-ef11-5704-ac76-bc852c15e125
-- title:
--   Ch10: eps ZPow Mul neg
-- statement:
--   The Ch10 construction uses the eps ZPow Mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L36-L39
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L36-L39

import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Mathlib.Tactic
import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsZPowMul_neg (m : Int) (x : PhiInt) :
    epsZPowMul m (-x) = -(epsZPowMul m x) := by sorry
