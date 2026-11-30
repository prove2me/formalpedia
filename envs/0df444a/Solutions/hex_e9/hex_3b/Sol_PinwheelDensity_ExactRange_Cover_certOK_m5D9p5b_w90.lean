-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w90
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:25.34688+00:00
-- url     : https://prove2.me/submissions/39ef9759-ddfa-4695-9ff1-cff7ca379a7f

import Definitions.hex_10.hex_49.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w90

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW90 = true := by decide +kernel
