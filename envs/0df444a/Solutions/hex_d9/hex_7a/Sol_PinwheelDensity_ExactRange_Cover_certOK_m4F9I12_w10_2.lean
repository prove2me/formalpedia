-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:11.531912+00:00
-- url     : https://prove2.me/submissions/674cf4a2-8b37-4d34-b41b-30f7c4ae4009

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_65.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w10
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I12W10 = true := by
  first | rfl | decide
