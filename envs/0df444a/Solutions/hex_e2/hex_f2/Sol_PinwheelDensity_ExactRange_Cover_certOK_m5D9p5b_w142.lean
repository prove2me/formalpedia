-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w142
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.306845+00:00
-- url     : https://prove2.me/submissions/0e3655ba-62ec-4f6a-bf0d-01a8a2cf95d5

import Definitions.hex_55.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w142

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW142 = true := by decide +kernel
