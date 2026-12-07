-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.epsInv_mul_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.938866+00:00
-- url     : https://prove2.me/submissions/10aee502-ea29-4f4b-b03c-874cc85abc45

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
theorem solution : epsInv * eps = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
