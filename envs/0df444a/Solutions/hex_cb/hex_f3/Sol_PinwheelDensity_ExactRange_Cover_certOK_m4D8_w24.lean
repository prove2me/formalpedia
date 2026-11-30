-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:13.391841+00:00
-- url     : https://prove2.me/submissions/d37034db-7013-4f49-950a-100f97c5bec6

import Definitions.hex_33.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m4D8_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W24 = true := by decide +kernel
