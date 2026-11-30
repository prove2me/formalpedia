-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:48.647628+00:00
-- url     : https://prove2.me/submissions/25051723-9ddb-4f51-b83d-43e453d22afa

import Definitions.hex_4e.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W52 = true := by decide +kernel
