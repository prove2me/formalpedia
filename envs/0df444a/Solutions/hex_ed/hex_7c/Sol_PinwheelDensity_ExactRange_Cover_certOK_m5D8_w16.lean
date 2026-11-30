-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:27.989285+00:00
-- url     : https://prove2.me/submissions/22ee528b-0c31-4628-b7fc-67c077d46e79

import Definitions.hex_20.hex_32.Def_PinwheelDensity_ExactRange_Cert_m5D8_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W16 = true := by decide +kernel
