-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:37.115081+00:00
-- url     : https://prove2.me/submissions/6980a73e-c34c-467a-aa4f-d6d6e16aadfd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_27.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W0 = true := by
  first | rfl | decide
