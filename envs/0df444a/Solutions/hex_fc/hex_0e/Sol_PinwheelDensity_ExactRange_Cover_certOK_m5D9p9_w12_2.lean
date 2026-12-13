-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:43.923131+00:00
-- url     : https://prove2.me/submissions/7a8e032c-b1aa-41cb-861d-a1a8781b6404

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_97.hex_86.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w12
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W12 = true := by
  first | rfl | decide
