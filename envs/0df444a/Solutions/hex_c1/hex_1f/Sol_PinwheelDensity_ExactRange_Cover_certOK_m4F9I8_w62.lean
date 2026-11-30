-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:29.050435+00:00
-- url     : https://prove2.me/submissions/5f703f2d-0627-4300-bf82-7ad33d630aa7

import Definitions.hex_f3.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W62 = true := by decide +kernel
