-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w121
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.039944+00:00
-- url     : https://prove2.me/submissions/93376950-163c-48d4-a68d-f209bb8002c2

import Definitions.hex_bc.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w121

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W121 = true := by decide +kernel
