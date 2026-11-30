-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:07:49.632381+00:00
-- url     : https://prove2.me/submissions/21fcb0cc-b303-4f45-810d-56b96052f1f9

import Definitions.hex_57.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W40 = true := by decide +kernel
