-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w44
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:17.3437+00:00
-- url     : https://prove2.me/submissions/80e86cd1-0ee0-4f24-8c72-fa7cc2315717

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_da.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m5D8_w44
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W44 = true := by
  first | rfl | decide
