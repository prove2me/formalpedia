-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w58
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:47:09.80344+00:00
-- url     : https://prove2.me/submissions/da4c8522-3847-43a1-ae5a-f8155de99dcf

import Definitions.hex_c5.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D8_w58

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W58 = true := by decide +kernel
