-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w123
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:47.593262+00:00
-- url     : https://prove2.me/submissions/5a794a09-f26d-4dd3-984f-40d95739a6f5

import Definitions.hex_f4.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w123

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W123 = true := by decide +kernel
