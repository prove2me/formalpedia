-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w59
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.379749+00:00
-- url     : https://prove2.me/submissions/0f8dad8a-027c-4c73-b23e-e936d3c61b17

import Definitions.hex_26.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w59

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW59 = true := by decide +kernel
