-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w57
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:24.662233+00:00
-- url     : https://prove2.me/submissions/ff28b63f-2b7c-4a31-95bb-6021aa7b40e7

import Definitions.hex_2f.hex_19.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w57

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W57 = true := by decide +kernel
