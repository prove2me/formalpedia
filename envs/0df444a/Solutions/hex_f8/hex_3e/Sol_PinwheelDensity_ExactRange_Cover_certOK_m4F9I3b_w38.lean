-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:30.036478+00:00
-- url     : https://prove2.me/submissions/327657cd-03c3-4f09-babf-f86c5ca43d3c

import Definitions.hex_59.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW38 = true := by decide +kernel
