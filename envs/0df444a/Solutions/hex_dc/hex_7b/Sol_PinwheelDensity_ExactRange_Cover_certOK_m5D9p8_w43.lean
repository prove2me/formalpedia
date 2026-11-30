-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:25.545505+00:00
-- url     : https://prove2.me/submissions/88b36fc7-9406-4182-b2b3-b2b59c52a251

import Definitions.hex_11.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W43 = true := by decide +kernel
