-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.786379+00:00
-- url     : https://prove2.me/submissions/8db3e4ca-44e2-4d00-9a9a-717bee9ced72

import Definitions.hex_4f.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W54 = true := by decide +kernel
