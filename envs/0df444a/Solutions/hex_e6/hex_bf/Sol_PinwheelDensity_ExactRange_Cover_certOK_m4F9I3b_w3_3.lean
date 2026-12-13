-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:05.853414+00:00
-- url     : https://prove2.me/submissions/a5a08df7-fe2c-4819-bf89-965e4aa1d309

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bb.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w3
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I3bW3 = true := by
  first | rfl | decide
