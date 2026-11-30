-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:09:05.696137+00:00
-- url     : https://prove2.me/submissions/cca19c27-135f-44bb-8644-05134f469ac0

import Definitions.hex_23.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW36 = true := by decide +kernel
