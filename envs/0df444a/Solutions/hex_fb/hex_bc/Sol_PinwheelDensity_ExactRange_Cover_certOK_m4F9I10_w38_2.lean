-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w38
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:10.631902+00:00
-- url     : https://prove2.me/submissions/f7f2ed20-2a90-4742-b1c0-8d56592cdec8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_fb.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w38
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I10W38 = true := by
  first | rfl | decide
