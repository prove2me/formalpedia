-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.505596+00:00
-- url     : https://prove2.me/submissions/712958b8-97d9-4aae-a0d7-c1178a27f70d

import Definitions.hex_c2.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW8 = true := by decide +kernel
