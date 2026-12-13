-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:37.039974+00:00
-- url     : https://prove2.me/submissions/e48e9c05-5968-4698-90b5-cb562e1d91cc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2a.hex_be.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w3
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I12W3 = true := by
  first | rfl | decide
