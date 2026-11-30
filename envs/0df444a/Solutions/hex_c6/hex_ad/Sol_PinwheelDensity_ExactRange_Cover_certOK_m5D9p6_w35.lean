-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.262252+00:00
-- url     : https://prove2.me/submissions/4f829657-6579-4327-b77d-619daf8fc756

import Definitions.hex_ea.hex_6b.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W35 = true := by decide +kernel
