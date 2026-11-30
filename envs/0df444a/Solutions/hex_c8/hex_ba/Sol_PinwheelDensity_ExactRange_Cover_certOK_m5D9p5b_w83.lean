-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w83
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:44.519776+00:00
-- url     : https://prove2.me/submissions/907e445f-6c69-4826-accc-96c0ef767229

import Definitions.hex_61.hex_da.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w83

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW83 = true := by decide +kernel
