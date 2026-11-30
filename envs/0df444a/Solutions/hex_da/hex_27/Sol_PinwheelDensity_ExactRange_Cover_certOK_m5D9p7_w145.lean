-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w145
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:27.809495+00:00
-- url     : https://prove2.me/submissions/687acd92-5683-4340-a191-b61e10c17795

import Definitions.hex_17.hex_ee.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w145

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W145 = true := by decide +kernel
