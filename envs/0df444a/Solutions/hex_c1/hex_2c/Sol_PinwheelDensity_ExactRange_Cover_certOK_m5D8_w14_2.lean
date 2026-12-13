-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:20.708744+00:00
-- url     : https://prove2.me/submissions/182898f9-930d-4124-bddb-b436868644da

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_78.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w14
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W14 = true := by
  first | rfl | decide
