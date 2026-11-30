-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w159
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:39.266131+00:00
-- url     : https://prove2.me/submissions/9768a2f4-df63-46a1-8716-66aeae922192

import Definitions.hex_d4.hex_78.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w159

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W159 = true := by decide +kernel
