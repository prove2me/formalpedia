-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:10.455552+00:00
-- url     : https://prove2.me/submissions/13b350d7-24ad-49bd-905a-1ec208189953

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_35.hex_d7.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w15
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I10W15 = true := by
  first | rfl | decide
