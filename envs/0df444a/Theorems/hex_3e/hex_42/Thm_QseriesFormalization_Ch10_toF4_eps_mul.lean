-- Prove2me | Theorems.hex_3e.hex_42.Thm_QseriesFormalization_Ch10_toF4_eps_mul
-- name    : QseriesFormalization.Ch10.toF4_eps_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:36:34.045934+00:00
-- url     : https://prove2.me/theorems/3e421ea4-e7ec-5a06-8f4e-48d387a251c6
-- title:
--   Ch10: to F4 eps mul
-- statement:
--   The Ch10 construction uses the to F4 eps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L18-L26
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L18-L26

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.toF4_eps_mul (x : PhiInt) :
    toF4 (PhiInt.eps * x) = ((toF4 x).1 + (toF4 x).2, (toF4 x).1) := by sorry
