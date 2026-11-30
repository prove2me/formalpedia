-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.401447+00:00
-- url     : https://prove2.me/submissions/ea7adbef-70f2-4046-9de4-a7e1ae623000

import Definitions.hex_22.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W1 = true := by decide +kernel
