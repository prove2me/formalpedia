-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w172
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:25.137727+00:00
-- url     : https://prove2.me/submissions/bca80d7a-7d66-4535-8a11-64dab8c77ff1

import Definitions.hex_e0.hex_48.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w172

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W172 = true := by decide +kernel
