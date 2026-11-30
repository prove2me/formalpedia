-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w146
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.058929+00:00
-- url     : https://prove2.me/submissions/f29297d3-fa78-49e6-9efb-fd65153a7b9c

import Definitions.hex_b3.hex_57.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w146

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W146 = true := by decide +kernel
