-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w132
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:01.094612+00:00
-- url     : https://prove2.me/submissions/fed8dc9e-982b-4094-8d8f-ca095e574a56

import Definitions.hex_18.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w132

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W132 = true := by decide +kernel
