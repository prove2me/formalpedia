-- Prove2me | Theorems.hex_0c.hex_ff.Thm_QseriesFormalization_Ch10_negOnePowInt_two_mul
-- name    : QseriesFormalization.Ch10.negOnePowInt_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:51.936195+00:00
-- url     : https://prove2.me/theorems/0cff9248-d346-5a09-b841-004e08e5b3b7
-- title:
--   Ch10: neg One Pow Int two mul
-- statement:
--   The Ch10 construction uses the neg One Pow Int two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L55-L57
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L55-L57

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.negOnePowInt_two_mul (n : Int) : negOnePowInt (2 * n) = 1 := by sorry
