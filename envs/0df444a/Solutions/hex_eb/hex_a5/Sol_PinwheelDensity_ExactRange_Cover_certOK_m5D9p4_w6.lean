-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:17:56.544127+00:00
-- url     : https://prove2.me/submissions/2c0cc5f3-a47b-49bd-953c-660532cce4e7

import Definitions.hex_9b.hex_c9.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W6 = true := by decide +kernel
