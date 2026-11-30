-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w99
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.150173+00:00
-- url     : https://prove2.me/submissions/35c8bbde-19c0-4bb3-8732-751a687935c1

import Definitions.hex_d0.hex_20.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w99

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW99 = true := by decide +kernel
