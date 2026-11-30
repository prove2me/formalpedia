-- Prove2me | Theorems.hex_25.hex_53.Thm_QseriesFormalization_Ch10_Q_eq_two_mul_E
-- name    : QseriesFormalization.Ch10.Q_eq_two_mul_E
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:28:15.78611+00:00
-- url     : https://prove2.me/theorems/2553b5ed-6d60-44d0-bc2c-282e0b0d54f0
-- title:
--   Ch10: Q eq two mul E
-- statement:
--   The Ch10 construction uses the Q eq two mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L38-L40
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L38-L40

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.Q_eq_two_mul_E (k r : Int) : Q k r = 2 * E k r := by sorry
