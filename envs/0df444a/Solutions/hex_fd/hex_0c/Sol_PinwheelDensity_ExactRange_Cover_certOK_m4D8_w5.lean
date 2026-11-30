-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:11.474969+00:00
-- url     : https://prove2.me/submissions/7d659806-69c4-4a5a-b47c-53ef42cd659e

import Definitions.hex_d3.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D8_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W5 = true := by decide +kernel
