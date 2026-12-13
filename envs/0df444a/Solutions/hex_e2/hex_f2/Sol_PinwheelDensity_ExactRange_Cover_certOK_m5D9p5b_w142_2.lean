-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w142
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:12.280648+00:00
-- url     : https://prove2.me/submissions/fdae0634-2e92-4a2a-8148-25391c094393

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_55.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w142
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW142 = true := by
  first | rfl | decide
