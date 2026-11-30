-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w149
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.509623+00:00
-- url     : https://prove2.me/submissions/9e2d8f50-039d-404d-bfc9-13eabeba62a5

import Definitions.hex_b4.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w149

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W149 = true := by decide +kernel
