-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:05.98089+00:00
-- url     : https://prove2.me/submissions/6d241570-f239-4790-a019-60ea0f8f19dd

import Definitions.hex_38.hex_73.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW42 = true := by decide +kernel
