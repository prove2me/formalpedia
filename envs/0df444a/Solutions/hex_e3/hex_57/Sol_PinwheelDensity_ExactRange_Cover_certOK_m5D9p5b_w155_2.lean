-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:37.852093+00:00
-- url     : https://prove2.me/submissions/c1de0f7c-f8b0-4579-9dd5-23b17aadf66f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ea.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w155
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW155 = true := by
  first | rfl | decide
