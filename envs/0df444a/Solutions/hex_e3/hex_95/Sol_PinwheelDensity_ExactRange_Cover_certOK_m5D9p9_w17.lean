-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:51.277497+00:00
-- url     : https://prove2.me/submissions/6421c9dd-9099-482f-94e4-c33020842aa1

import Definitions.hex_9e.hex_05.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W17 = true := by decide +kernel
