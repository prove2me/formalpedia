-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:32:20.014781+00:00
-- url     : https://prove2.me/submissions/97c18896-3d1a-45b3-8461-f304c5dd849c

import Definitions.hex_ee.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW35 = true := by decide +kernel
