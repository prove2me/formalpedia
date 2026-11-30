-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w106
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.877194+00:00
-- url     : https://prove2.me/submissions/edfe9323-4ea6-4c38-a040-08ae94fd3801

import Definitions.hex_d3.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w106

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW106 = true := by decide +kernel
