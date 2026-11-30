-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:54.140136+00:00
-- url     : https://prove2.me/submissions/40b4d246-c199-49ff-85a8-09a8e90c86e2

import Definitions.hex_96.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W61 = true := by decide +kernel
