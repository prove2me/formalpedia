-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:10.592312+00:00
-- url     : https://prove2.me/submissions/6f557b52-42c6-4d6d-b874-1f94d93685f5

import Definitions.hex_b5.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW10 = true := by decide +kernel
