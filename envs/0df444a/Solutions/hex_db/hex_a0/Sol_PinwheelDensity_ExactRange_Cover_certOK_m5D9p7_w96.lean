-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w96
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.855944+00:00
-- url     : https://prove2.me/submissions/df968c68-e786-4849-9832-6fce06c78b99

import Definitions.hex_5d.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w96

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W96 = true := by decide +kernel
