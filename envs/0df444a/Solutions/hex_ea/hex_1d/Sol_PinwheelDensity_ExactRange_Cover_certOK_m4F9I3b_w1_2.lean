-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:12.065296+00:00
-- url     : https://prove2.me/submissions/8e1b0905-72f9-49f2-b8eb-c97b0dd1cc5f

import Definitions.hex_b9.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW1 = true := by decide +kernel
