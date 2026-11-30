-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w142
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.039246+00:00
-- url     : https://prove2.me/submissions/96a00b43-40ed-4dfb-95ad-766669783a6e

import Definitions.hex_2a.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w142

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W142 = true := by decide +kernel
