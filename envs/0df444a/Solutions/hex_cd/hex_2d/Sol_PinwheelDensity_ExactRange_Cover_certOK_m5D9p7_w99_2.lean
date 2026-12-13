-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w99
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:00.983316+00:00
-- url     : https://prove2.me/submissions/119fdfbb-36ff-4655-b307-dbb36f27d624

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ea.hex_9d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w99
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W99 = true := by
  first | rfl | decide
