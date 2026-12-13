-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w91
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:23.099669+00:00
-- url     : https://prove2.me/submissions/3885099b-17fe-42d8-8846-396d50448772

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6c.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w91
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W91 = true := by
  first | rfl | decide
