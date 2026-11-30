-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w107
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:46.505656+00:00
-- url     : https://prove2.me/submissions/50723add-f621-47c4-b86c-192a90cb9f83

import Definitions.hex_b5.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w107

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W107 = true := by decide +kernel
