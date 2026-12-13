-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5F9I1_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:43.925883+00:00
-- url     : https://prove2.me/submissions/6d96b9ee-b2f0-48b9-bcc1-3b6269aaa1e2

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b8.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w3
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5F9I1W3 = true := by
  first | rfl | decide
