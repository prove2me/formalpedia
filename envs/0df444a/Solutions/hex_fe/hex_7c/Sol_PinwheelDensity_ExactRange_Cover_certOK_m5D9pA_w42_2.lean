-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:42.775589+00:00
-- url     : https://prove2.me/submissions/b50f1017-feb3-440d-92bc-1ae03ecfc861

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_38.hex_73.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w42
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9pAW42 = true := by
  first | rfl | decide
