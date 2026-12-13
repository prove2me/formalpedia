-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w46
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:31.94332+00:00
-- url     : https://prove2.me/submissions/9b4f405b-1659-45b1-a109-b3cf3a1b0b69

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_97.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4D9_w46
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W46 = true := by
  first | rfl | decide
