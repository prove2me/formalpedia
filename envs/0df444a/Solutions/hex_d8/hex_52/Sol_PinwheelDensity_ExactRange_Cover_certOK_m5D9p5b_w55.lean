-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:29.300696+00:00
-- url     : https://prove2.me/submissions/db7be0b8-a3e6-4716-b847-8c6997d183ab

import Definitions.hex_df.hex_40.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW55 = true := by decide +kernel
