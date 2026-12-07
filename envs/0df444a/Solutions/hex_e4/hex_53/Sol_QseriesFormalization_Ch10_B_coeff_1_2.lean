-- Prove2me | solution 2 for QseriesFormalization.Ch10.B_coeff_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:42.713554+00:00
-- url     : https://prove2.me/submissions/4317ed86-26d8-4203-896e-7e03b3a34dbb

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
theorem solution : BCoeff 1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
