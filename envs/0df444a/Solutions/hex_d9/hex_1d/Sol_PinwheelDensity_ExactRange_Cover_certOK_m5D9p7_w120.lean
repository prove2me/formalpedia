-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w120
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:54.159138+00:00
-- url     : https://prove2.me/submissions/4788002c-6bf6-4425-a005-ede782a10db9

import Definitions.hex_82.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w120

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W120 = true := by decide +kernel
