-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:21.625164+00:00
-- url     : https://prove2.me/submissions/73ab9f5c-7abc-4ad3-ba3c-ca1e222e2966

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7d.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w11
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W11 = true := by
  first | rfl | decide
