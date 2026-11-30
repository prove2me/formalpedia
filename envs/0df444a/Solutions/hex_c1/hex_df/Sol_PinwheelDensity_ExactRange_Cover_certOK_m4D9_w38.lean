-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:22.147295+00:00
-- url     : https://prove2.me/submissions/cb893bd7-a3f9-4ad8-9f4b-4bd4e7272794

import Definitions.hex_e7.hex_b3.Def_PinwheelDensity_ExactRange_Cert_m4D9_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W38 = true := by decide +kernel
