-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w123
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.549394+00:00
-- url     : https://prove2.me/submissions/af3b9a84-c39c-43f1-96d0-c2700f310ffb

import Definitions.hex_0b.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w123

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW123 = true := by decide +kernel
