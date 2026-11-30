-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.549542+00:00
-- url     : https://prove2.me/submissions/1dd2eb9b-2a9a-4469-8d84-ba9459a837f8

import Definitions.hex_47.hex_ed.Def_PinwheelDensity_ExactRange_Cert_m4D9_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W48 = true := by decide +kernel
