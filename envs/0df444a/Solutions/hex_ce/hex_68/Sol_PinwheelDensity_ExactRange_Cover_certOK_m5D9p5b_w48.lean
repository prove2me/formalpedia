-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.486342+00:00
-- url     : https://prove2.me/submissions/c1912ea4-2512-43b6-a3ad-a18b006437e7

import Definitions.hex_13.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW48 = true := by decide +kernel
