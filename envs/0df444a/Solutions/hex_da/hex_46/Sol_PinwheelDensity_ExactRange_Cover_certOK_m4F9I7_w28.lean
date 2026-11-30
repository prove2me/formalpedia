-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:06.978259+00:00
-- url     : https://prove2.me/submissions/d91f1c5a-3ec2-4ae2-8834-faec0aa96caa

import Definitions.hex_03.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W28 = true := by decide +kernel
