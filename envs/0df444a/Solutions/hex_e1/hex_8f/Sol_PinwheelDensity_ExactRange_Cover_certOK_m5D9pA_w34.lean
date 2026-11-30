-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:51.20707+00:00
-- url     : https://prove2.me/submissions/f720cb7e-5f62-4e33-9b23-a9401998486a

import Definitions.hex_cf.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW34 = true := by decide +kernel
