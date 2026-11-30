-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.295221+00:00
-- url     : https://prove2.me/submissions/b67bba18-9920-4d9c-b493-a8855742d380

import Definitions.hex_9f.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W37 = true := by decide +kernel
