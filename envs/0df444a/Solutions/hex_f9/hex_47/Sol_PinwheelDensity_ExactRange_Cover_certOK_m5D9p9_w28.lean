-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:30:18.650944+00:00
-- url     : https://prove2.me/submissions/edf25eb8-2015-4ec1-9198-83abe3a55203

import Definitions.hex_c1.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W28 = true := by decide +kernel
