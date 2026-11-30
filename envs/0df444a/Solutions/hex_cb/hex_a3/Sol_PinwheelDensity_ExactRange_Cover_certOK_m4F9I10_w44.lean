-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:53.814975+00:00
-- url     : https://prove2.me/submissions/c5614223-8b1c-427a-9dae-388ec1c3c8e7

import Definitions.hex_0c.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W44 = true := by decide +kernel
