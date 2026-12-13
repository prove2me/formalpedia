-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w28
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:51.829907+00:00
-- url     : https://prove2.me/submissions/272c9b5a-e212-4eb1-a73e-fce1293b95f5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ba.hex_93.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w28
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W28 = true := by
  first | rfl | decide
