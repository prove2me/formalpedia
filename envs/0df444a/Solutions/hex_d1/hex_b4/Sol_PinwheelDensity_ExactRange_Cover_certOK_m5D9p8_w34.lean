-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.510035+00:00
-- url     : https://prove2.me/submissions/d5e23640-5fee-4c0a-a72d-c5141ce4d347

import Definitions.hex_50.hex_ea.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W34 = true := by decide +kernel
