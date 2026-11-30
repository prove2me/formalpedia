-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:55.563911+00:00
-- url     : https://prove2.me/submissions/3b6ebcd0-30e3-43a9-b131-a2d074492995

import Definitions.hex_ad.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W1 = true := by decide +kernel
