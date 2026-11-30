-- Prove2me | Theorems.hex_41.hex_65.Thm_QseriesFormalization_Ch10_not_both_bad_iota
-- name    : QseriesFormalization.Ch10.not_both_bad_iota
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:53:18.819324+00:00
-- url     : https://prove2.me/theorems/41659f36-dbb3-51a2-aad3-eb0b7e81c4aa
-- title:
--   Ch10: not both bad iota
-- statement:
--   The Ch10 construction uses the not both bad iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_BadClass.lean#L31-L39
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_BadClass.lean#L31-L39

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.not_both_bad_iota
    (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0)) :
    ¬ ConjugateBadPair x c := by sorry
