-- Prove2me | Theorems.hex_2a.hex_f9.Thm_QseriesFormalization_Ch10_PhiInt_star_mul_eq_norm
-- name    : QseriesFormalization.Ch10.PhiInt.star_mul_eq_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:44:44.395631+00:00
-- url     : https://prove2.me/theorems/2af9e43f-92ff-5f57-8eb2-11aa3dfc476e
-- title:
--   Phi Int: star mul eq norm
-- statement:
--   The Phi Int construction uses the star mul eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L186-L188
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L186-L188

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.star_mul_eq_norm (x : PhiInt) :
    star x * x = ⟨norm x, 0⟩ := by sorry
