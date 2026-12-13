-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w122
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:42.026378+00:00
-- url     : https://prove2.me/submissions/866c725c-dbce-4324-9d70-ba20b9e71da9

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_25.hex_61.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w122
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W122 = true := by
  first | rfl | decide
