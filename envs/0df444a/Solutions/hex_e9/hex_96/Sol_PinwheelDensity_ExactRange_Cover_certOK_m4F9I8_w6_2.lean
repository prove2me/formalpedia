-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:05:14.085372+00:00
-- url     : https://prove2.me/submissions/8c6d5539-ba4d-4b15-9827-c8abebae352e

import Definitions.hex_f4.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W6 = true := by decide +kernel
