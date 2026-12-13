-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:42.684461+00:00
-- url     : https://prove2.me/submissions/32d44149-91c8-45bf-8b3f-6b9dd389e955

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w34
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9pAW34 = true := by
  first | rfl | decide
