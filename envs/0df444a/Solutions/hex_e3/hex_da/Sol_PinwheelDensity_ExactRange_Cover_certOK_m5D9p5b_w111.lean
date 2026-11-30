-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w111
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:37.641562+00:00
-- url     : https://prove2.me/submissions/33cfe35b-d771-4aae-8437-3a82feff7a6c

import Definitions.hex_33.hex_39.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w111

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW111 = true := by decide +kernel
