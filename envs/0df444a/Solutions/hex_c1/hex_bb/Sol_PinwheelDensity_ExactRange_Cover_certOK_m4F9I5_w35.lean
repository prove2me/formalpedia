-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:16.036107+00:00
-- url     : https://prove2.me/submissions/e4ba338a-633e-4ce9-86a6-fa7809959d94

import Definitions.hex_45.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W35 = true := by decide +kernel
