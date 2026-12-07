-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.norm_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:15.485606+00:00
-- url     : https://prove2.me/submissions/99d1584e-be23-4220-b9d2-efc0dcbc02bf

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
theorem solution : norm eps = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
