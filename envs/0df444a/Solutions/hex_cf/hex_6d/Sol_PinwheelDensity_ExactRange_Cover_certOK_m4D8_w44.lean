-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:24.553291+00:00
-- url     : https://prove2.me/submissions/af0011f3-0dd9-4806-b6bf-1debbc8cdb3f

import Definitions.hex_d4.hex_03.Def_PinwheelDensity_ExactRange_Cert_m4D8_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W44 = true := by decide +kernel
