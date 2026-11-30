-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w92
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.498559+00:00
-- url     : https://prove2.me/submissions/3874aa50-955a-494f-9edf-b9b1f0b70721

import Definitions.hex_68.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w92

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW92 = true := by decide +kernel
