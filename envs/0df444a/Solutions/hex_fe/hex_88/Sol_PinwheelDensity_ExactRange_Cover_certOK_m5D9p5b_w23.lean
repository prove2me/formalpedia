-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:39:41.110363+00:00
-- url     : https://prove2.me/submissions/0aa8ca29-9d0b-4594-990e-4863fc0736d0

import Definitions.hex_de.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW23 = true := by decide +kernel
