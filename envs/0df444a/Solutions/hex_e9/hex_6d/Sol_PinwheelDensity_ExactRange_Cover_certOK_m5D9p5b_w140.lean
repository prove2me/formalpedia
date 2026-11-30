-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w140
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:12.048538+00:00
-- url     : https://prove2.me/submissions/90e79bad-ae58-46b2-b1c7-64259efd22f6

import Definitions.hex_e4.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w140

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW140 = true := by decide +kernel
