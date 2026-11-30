-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w184
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.648012+00:00
-- url     : https://prove2.me/submissions/13e3e102-d96c-4b98-9c2f-f4f28728cb7d

import Definitions.hex_f8.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w184

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W184 = true := by decide +kernel
