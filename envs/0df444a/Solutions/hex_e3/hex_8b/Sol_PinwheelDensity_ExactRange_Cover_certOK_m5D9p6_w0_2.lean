-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:38.139485+00:00
-- url     : https://prove2.me/submissions/e0eca9de-eef0-4079-af5c-95022837ffd5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_9f.hex_31.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W0 = true := by
  first | rfl | decide
