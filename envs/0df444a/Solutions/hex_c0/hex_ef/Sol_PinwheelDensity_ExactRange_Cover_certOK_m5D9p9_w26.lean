-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:48:26.375768+00:00
-- url     : https://prove2.me/submissions/3b39cf5d-4aa7-46ad-b038-1ef09350148b

import Definitions.hex_9e.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W26 = true := by decide +kernel
