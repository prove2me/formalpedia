-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.242932+00:00
-- url     : https://prove2.me/submissions/b3eb5452-2ea9-4705-b853-dea88432d132

import Definitions.hex_93.hex_75.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW10 = true := by decide +kernel
