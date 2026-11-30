-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w98
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.024955+00:00
-- url     : https://prove2.me/submissions/a267e937-56e1-4fbf-8e38-d677fa35288c

import Definitions.hex_94.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w98

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W98 = true := by decide +kernel
