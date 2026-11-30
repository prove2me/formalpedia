-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w58
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.201414+00:00
-- url     : https://prove2.me/submissions/793e3711-1d22-48f8-9f3b-d3a0001abf37

import Definitions.hex_c9.hex_93.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w58

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W58 = true := by decide +kernel
