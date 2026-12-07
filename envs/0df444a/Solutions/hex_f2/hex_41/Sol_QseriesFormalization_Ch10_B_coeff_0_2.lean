-- Prove2me | solution 2 for QseriesFormalization.Ch10.B_coeff_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:49.877179+00:00
-- url     : https://prove2.me/submissions/06b6e88e-91d7-4b3f-8a55-c3f0cd60f63e

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
theorem solution : BCoeff 0 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
