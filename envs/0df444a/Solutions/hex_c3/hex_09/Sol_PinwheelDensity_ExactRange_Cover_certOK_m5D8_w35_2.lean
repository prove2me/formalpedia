-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.964502+00:00
-- url     : https://prove2.me/submissions/dcde0689-c1bf-4537-886e-812f3f393e97

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6c.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D8_w35
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W35 = true := by
  first | rfl | decide
