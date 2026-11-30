-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w127
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:08.809701+00:00
-- url     : https://prove2.me/submissions/67a271d0-0335-4818-a87c-5b483ea098f2

import Definitions.hex_1d.hex_39.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w127

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W127 = true := by decide +kernel
