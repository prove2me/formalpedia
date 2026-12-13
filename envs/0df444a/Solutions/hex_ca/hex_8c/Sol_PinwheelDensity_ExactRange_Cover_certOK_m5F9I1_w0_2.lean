-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5F9I1_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:41.696898+00:00
-- url     : https://prove2.me/submissions/0fb525c2-8c4f-4241-b548-688abcf1fd98

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_54.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5F9I1W0 = true := by
  first | rfl | decide
