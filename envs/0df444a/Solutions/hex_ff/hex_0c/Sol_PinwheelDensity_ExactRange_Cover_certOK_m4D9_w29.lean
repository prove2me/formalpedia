-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:43.398976+00:00
-- url     : https://prove2.me/submissions/58095adf-6763-40c7-974c-365ffeeb4164

import Definitions.hex_27.hex_25.Def_PinwheelDensity_ExactRange_Cert_m4D9_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W29 = true := by decide +kernel
