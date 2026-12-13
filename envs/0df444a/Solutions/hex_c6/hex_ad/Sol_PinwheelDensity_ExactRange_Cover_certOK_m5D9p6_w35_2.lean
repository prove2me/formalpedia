-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:07.240644+00:00
-- url     : https://prove2.me/submissions/39d6a1ea-2c7d-42e8-9cd5-b16aa7876a40

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ea.hex_6b.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w35
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W35 = true := by
  first | rfl | decide
