-- Prove2me | Theorems.hex_21.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_star_neg
-- name    : QseriesFormalization.Ch10.PhiInt.star_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:21.765262+00:00
-- url     : https://prove2.me/theorems/21178ff9-f8c2-567a-9b37-5e982223bac4
-- title:
--   Phi Int: star neg
-- statement:
--   The Phi Int construction uses the star neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L165-L169
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L165-L169

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.star_neg (x : PhiInt) : star (-x) = -(star x) := by sorry
