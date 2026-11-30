-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:55.628174+00:00
-- url     : https://prove2.me/submissions/bfdc8d38-6855-4b52-bd3d-8278596bdc17

import Definitions.hex_ce.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W10 = true := by decide +kernel
