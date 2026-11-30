-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w87
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:57.42871+00:00
-- url     : https://prove2.me/submissions/18ba634f-957e-40bb-9eee-0b33c4f4ac00

import Definitions.hex_bd.hex_0e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w87

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W87 = true := by decide +kernel
