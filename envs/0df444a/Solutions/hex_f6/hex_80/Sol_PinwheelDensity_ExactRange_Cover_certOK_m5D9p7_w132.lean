-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w132
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.097296+00:00
-- url     : https://prove2.me/submissions/ccaeacb9-d5a4-4fe7-bf72-276fd7d098f8

import Definitions.hex_93.hex_44.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w132

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W132 = true := by decide +kernel
