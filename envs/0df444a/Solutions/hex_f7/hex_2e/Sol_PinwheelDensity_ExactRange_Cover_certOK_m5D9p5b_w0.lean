-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:45.934457+00:00
-- url     : https://prove2.me/submissions/2a49dfaf-b45a-4b67-ab27-45319fff83cc

import Definitions.hex_67.hex_ec.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW0 = true := by decide +kernel
