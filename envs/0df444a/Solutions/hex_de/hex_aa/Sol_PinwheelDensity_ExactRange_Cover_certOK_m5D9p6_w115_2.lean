-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w115
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:07.339315+00:00
-- url     : https://prove2.me/submissions/ba14b275-2d8c-437a-a144-719f30340285

import Definitions.hex_de.hex_52.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w115

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W115 = true := by decide +kernel
