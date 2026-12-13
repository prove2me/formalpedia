-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.363579+00:00
-- url     : https://prove2.me/submissions/a8519e0a-6c8f-4b9c-849e-b24b4b51f3bb

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c5.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D8_w58
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W58 = true := by
  first | rfl | decide
