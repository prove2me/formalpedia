-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:37:05.189725+00:00
-- url     : https://prove2.me/submissions/968ddd73-f1e7-4569-a0bc-4b690485079c

import Definitions.hex_29.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W27 = true := by decide +kernel
