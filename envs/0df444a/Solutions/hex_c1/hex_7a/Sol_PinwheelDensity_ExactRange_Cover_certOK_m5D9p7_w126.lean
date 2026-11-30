-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w126
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:46.231768+00:00
-- url     : https://prove2.me/submissions/eb4f1e0f-e87e-41e8-99a4-0290df22a577

import Definitions.hex_0f.hex_63.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w126

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W126 = true := by decide +kernel
