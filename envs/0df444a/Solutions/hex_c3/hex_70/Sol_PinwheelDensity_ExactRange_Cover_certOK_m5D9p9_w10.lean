-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:21:08.04689+00:00
-- url     : https://prove2.me/submissions/a8573702-7893-4b8d-9f7e-4757055ad3f8

import Definitions.hex_6f.hex_2e.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W10 = true := by decide +kernel
