-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:20.83415+00:00
-- url     : https://prove2.me/submissions/51609e81-ada9-4c72-bb1b-90bd883574b3

import Definitions.hex_4f.hex_23.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W1 = true := by decide +kernel
