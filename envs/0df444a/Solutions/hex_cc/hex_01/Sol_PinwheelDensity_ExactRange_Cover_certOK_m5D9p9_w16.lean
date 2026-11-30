-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:51.207855+00:00
-- url     : https://prove2.me/submissions/08486eae-44d9-46fa-84b0-ac4f3840584a

import Definitions.hex_05.hex_d2.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W16 = true := by decide +kernel
