-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:24:44.766696+00:00
-- url     : https://prove2.me/submissions/e1a317ee-1012-48f8-9c62-45d44493aab3

import Definitions.hex_97.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4D9_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W46 = true := by decide +kernel
