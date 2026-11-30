-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:59.249246+00:00
-- url     : https://prove2.me/submissions/310c09d2-8973-40ad-8917-aaf69e79b6c9

import Definitions.hex_8e.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4D8_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W13 = true := by decide +kernel
