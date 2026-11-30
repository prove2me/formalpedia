-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w112
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.195797+00:00
-- url     : https://prove2.me/submissions/72d28d6f-b217-4e17-840f-26ef1c841a71

import Definitions.hex_03.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w112

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW112 = true := by decide +kernel
