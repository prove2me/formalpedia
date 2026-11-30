-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:19:37.121863+00:00
-- url     : https://prove2.me/submissions/52e0e05e-61cb-4377-a24b-18f5ef86c96e

import Definitions.hex_e3.hex_32.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W15 = true := by decide +kernel
