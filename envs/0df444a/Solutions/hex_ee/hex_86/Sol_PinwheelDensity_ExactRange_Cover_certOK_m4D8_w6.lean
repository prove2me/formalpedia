-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:54.311206+00:00
-- url     : https://prove2.me/submissions/bb6cf81a-4eae-466d-b690-99a79dda70db

import Definitions.hex_f1.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4D8_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W6 = true := by decide +kernel
