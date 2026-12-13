-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.935501+00:00
-- url     : https://prove2.me/submissions/ca8478ca-4df7-489e-8827-3c81c1271617

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c4.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w4
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I12W4 = true := by
  first | rfl | decide
