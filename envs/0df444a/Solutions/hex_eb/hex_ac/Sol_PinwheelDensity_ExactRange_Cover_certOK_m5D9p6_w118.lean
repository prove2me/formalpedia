-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w118
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.372434+00:00
-- url     : https://prove2.me/submissions/e1683056-30ff-4a7c-a5ed-aa4f54b0c0c3

import Definitions.hex_07.hex_63.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w118

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W118 = true := by decide +kernel
