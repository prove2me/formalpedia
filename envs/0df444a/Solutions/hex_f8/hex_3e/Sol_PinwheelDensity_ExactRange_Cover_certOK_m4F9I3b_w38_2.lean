-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w38
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.644473+00:00
-- url     : https://prove2.me/submissions/d16234fb-558d-4228-9e1f-2b41873859b2

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_59.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w38
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I3bW38 = true := by
  first | rfl | decide
