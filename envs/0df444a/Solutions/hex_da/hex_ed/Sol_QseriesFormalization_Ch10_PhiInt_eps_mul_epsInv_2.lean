-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.eps_mul_epsInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.876727+00:00
-- url     : https://prove2.me/submissions/af88ef19-ce8e-4beb-a418-f7a97e4a320a

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
theorem solution : eps * epsInv = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
