-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:49.737799+00:00
-- url     : https://prove2.me/submissions/372b488c-87d3-446d-98a1-3a22e9efca91

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e6.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w36
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W36 = true := by
  first | rfl | decide
