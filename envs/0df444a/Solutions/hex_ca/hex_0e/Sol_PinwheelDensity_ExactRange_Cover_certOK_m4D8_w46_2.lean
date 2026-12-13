-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w46
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:32.083481+00:00
-- url     : https://prove2.me/submissions/c4db21e7-7fc0-4124-a9e8-b7034fd66a54

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5c.hex_64.Def_PinwheelDensity_ExactRange_Cert_m4D8_w46
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W46 = true := by
  first | rfl | decide
