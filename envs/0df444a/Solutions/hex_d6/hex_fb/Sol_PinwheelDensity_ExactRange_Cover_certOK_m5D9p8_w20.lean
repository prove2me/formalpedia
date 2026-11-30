-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.022398+00:00
-- url     : https://prove2.me/submissions/aa8a85c3-1870-41fb-a3e3-e819789a0ec7

import Definitions.hex_e4.hex_97.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W20 = true := by decide +kernel
