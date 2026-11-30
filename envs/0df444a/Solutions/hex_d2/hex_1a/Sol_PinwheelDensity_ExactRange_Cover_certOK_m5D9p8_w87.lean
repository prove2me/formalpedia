-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w87
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.660131+00:00
-- url     : https://prove2.me/submissions/001684b2-0d2d-41d9-a04c-2c96626677e7

import Definitions.hex_34.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w87

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W87 = true := by decide +kernel
