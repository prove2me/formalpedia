-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:13.042399+00:00
-- url     : https://prove2.me/submissions/04c9d281-35ea-4f32-9747-e6a3ade7c19b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_49.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m5D8_w8
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W8 = true := by
  first | rfl | decide
