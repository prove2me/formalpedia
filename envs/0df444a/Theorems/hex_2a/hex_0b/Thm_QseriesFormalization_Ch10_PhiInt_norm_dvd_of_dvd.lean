-- Prove2me | Theorems.hex_2a.hex_0b.Thm_QseriesFormalization_Ch10_PhiInt_norm_dvd_of_dvd
-- name    : QseriesFormalization.Ch10.PhiInt.norm_dvd_of_dvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:15:24.761235+00:00
-- url     : https://prove2.me/theorems/2a0bad1b-8759-5f56-9a15-2ce3832da732
-- title:
--   Phi Int: norm dvd of dvd
-- statement:
--   The Phi Int construction uses the norm dvd of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L212-L214
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L212-L214

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.norm_dvd_of_dvd {x y : PhiInt} (h : x ∣ y) : norm x ∣ norm y := by sorry
