-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w144
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:24.659125+00:00
-- url     : https://prove2.me/submissions/62f2175b-fdb8-4409-983c-4099371c7c41

import Definitions.hex_12.hex_87.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w144

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW144 = true := by decide +kernel
