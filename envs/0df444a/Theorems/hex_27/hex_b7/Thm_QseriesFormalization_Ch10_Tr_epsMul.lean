-- Prove2me | Theorems.hex_27.hex_b7.Thm_QseriesFormalization_Ch10_Tr_epsMul
-- name    : QseriesFormalization.Ch10.Tr_epsMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:01:49.633132+00:00
-- url     : https://prove2.me/theorems/27b71756-ebc2-515e-8e9a-8d524aeebc84
-- title:
--   Ch10: Tr eps Mul
-- statement:
--   The Ch10 construction uses the Tr eps Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L56-L59
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean#L56-L59

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.Tr_epsMul (x : PhiInt) :
    Tr (epsMul x) = 3 * Tr x + windowComp x := by sorry
