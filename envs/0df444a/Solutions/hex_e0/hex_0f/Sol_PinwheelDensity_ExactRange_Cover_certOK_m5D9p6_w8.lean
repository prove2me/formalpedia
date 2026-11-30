-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:07.214157+00:00
-- url     : https://prove2.me/submissions/aed2069b-03b1-4ce7-b145-83b08de0b714

import Definitions.hex_5b.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W8 = true := by decide +kernel
