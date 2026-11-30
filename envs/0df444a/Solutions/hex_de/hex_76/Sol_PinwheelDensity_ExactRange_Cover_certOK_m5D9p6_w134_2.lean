-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w134
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.735922+00:00
-- url     : https://prove2.me/submissions/ee45fb2a-e47c-4d59-bc89-b91985da29e2

import Definitions.hex_38.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w134

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W134 = true := by decide +kernel
