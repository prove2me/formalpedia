-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.445489+00:00
-- url     : https://prove2.me/submissions/6f076956-499b-4d0e-bb10-da0a21e1ee55

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_27.hex_25.Def_PinwheelDensity_ExactRange_Cert_m4D9_w29
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W29 = true := by
  first | rfl | decide
