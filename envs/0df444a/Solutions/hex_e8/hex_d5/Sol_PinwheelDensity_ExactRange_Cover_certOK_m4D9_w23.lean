-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:19:31.549294+00:00
-- url     : https://prove2.me/submissions/6af1b88b-2420-46e7-acbf-f1356c56c1eb

import Definitions.hex_08.hex_09.Def_PinwheelDensity_ExactRange_Cert_m4D9_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W23 = true := by decide +kernel
