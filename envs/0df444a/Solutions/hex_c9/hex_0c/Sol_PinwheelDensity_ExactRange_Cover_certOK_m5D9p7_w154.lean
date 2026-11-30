-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w154
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.998586+00:00
-- url     : https://prove2.me/submissions/50c15e3e-4aff-4024-836c-c0bf418affc4

import Definitions.hex_0f.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w154

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W154 = true := by decide +kernel
