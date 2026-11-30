-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:56:38.884129+00:00
-- url     : https://prove2.me/submissions/55b517ce-7303-4b70-92d8-541f7fe960a7

import Definitions.hex_29.hex_42.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W40 = true := by decide +kernel
