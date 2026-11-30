-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w84
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.919051+00:00
-- url     : https://prove2.me/submissions/82e12e0a-3a62-4c4b-9683-da8cb503e35d

import Definitions.hex_b2.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w84

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W84 = true := by decide +kernel
