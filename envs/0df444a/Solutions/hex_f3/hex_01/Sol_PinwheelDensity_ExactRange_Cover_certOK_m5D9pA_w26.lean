-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:22:26.20823+00:00
-- url     : https://prove2.me/submissions/60ef87f7-8923-46b5-8723-3e1840812585

import Definitions.hex_08.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW26 = true := by decide +kernel
