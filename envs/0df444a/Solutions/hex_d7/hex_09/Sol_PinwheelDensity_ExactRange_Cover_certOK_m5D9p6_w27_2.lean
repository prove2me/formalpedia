-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.716178+00:00
-- url     : https://prove2.me/submissions/3f3cfab5-f4a5-4d47-93af-509af64f2fb7

import Definitions.hex_29.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W27 = true := by decide +kernel
