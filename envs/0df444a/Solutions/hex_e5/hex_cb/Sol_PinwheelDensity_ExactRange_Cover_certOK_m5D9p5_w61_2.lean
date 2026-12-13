-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:53.035237+00:00
-- url     : https://prove2.me/submissions/f29143ba-fd2e-4512-9459-bb048dd22514

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_96.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w61
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5W61 = true := by
  first | rfl | decide
