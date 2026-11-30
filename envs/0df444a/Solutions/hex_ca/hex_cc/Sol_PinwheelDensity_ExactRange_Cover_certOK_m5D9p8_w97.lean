-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w97
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.465798+00:00
-- url     : https://prove2.me/submissions/6cc54720-3205-43ce-bf42-eea6ff5c9d64

import Definitions.hex_cc.hex_08.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w97

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W97 = true := by decide +kernel
