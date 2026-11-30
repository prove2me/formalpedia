-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:19.886297+00:00
-- url     : https://prove2.me/submissions/79edd215-20c3-44cc-b274-e39a50a7b842

import Definitions.hex_79.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m4D8_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W35 = true := by decide +kernel
