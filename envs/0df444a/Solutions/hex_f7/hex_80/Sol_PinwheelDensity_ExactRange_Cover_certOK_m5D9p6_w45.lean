-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:36.340266+00:00
-- url     : https://prove2.me/submissions/9e2f054c-4c50-457b-b950-64a04484b0f0

import Definitions.hex_cd.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W45 = true := by decide +kernel
