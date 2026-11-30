-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:54.170971+00:00
-- url     : https://prove2.me/submissions/034885f1-9659-4f14-a523-7ac7b37c1148

import Definitions.hex_78.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W14 = true := by decide +kernel
