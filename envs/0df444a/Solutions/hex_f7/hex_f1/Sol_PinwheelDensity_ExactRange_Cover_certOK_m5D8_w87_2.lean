-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w87
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.09967+00:00
-- url     : https://prove2.me/submissions/089ad647-3458-482b-85a8-6d949597142b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_87.hex_72.Def_PinwheelDensity_ExactRange_Cert_m5D8_w87
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W87 = true := by
  first | rfl | decide
