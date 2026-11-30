-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:54:21.172923+00:00
-- url     : https://prove2.me/submissions/cecd9aa3-9da1-43f4-a2da-cd45f3a18aa3

import Definitions.hex_d3.hex_79.Def_PinwheelDensity_ExactRange_Cert_m5D8_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W30 = true := by decide +kernel
