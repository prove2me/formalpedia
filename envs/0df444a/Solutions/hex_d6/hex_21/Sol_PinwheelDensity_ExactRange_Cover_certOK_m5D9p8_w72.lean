-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w72
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.755674+00:00
-- url     : https://prove2.me/submissions/9596645a-5f00-444d-a7f9-a7b4761a3352

import Definitions.hex_b7.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w72

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W72 = true := by decide +kernel
