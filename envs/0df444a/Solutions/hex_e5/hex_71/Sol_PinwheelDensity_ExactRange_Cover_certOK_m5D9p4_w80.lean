-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w80
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:07:23.79714+00:00
-- url     : https://prove2.me/submissions/16f1e845-6926-46c5-b3ca-42dea585fec7

import Definitions.hex_0b.hex_15.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w80

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W80 = true := by decide +kernel
