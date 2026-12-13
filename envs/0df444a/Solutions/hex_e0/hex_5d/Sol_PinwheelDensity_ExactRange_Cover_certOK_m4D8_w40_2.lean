-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:35.372518+00:00
-- url     : https://prove2.me/submissions/3a5c9fc4-46fb-4ad2-9f05-3fa46cf8e22b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_77.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m4D8_w40
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W40 = true := by
  first | rfl | decide
