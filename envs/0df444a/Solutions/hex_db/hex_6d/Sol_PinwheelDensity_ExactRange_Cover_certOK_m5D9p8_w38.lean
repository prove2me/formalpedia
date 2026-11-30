-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.211462+00:00
-- url     : https://prove2.me/submissions/b1cdf6b2-94a3-43b9-8767-cadff4718b03

import Definitions.hex_b1.hex_09.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W38 = true := by decide +kernel
