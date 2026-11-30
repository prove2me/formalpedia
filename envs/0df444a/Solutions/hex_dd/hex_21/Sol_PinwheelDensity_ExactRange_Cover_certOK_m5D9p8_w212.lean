-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w212
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.072885+00:00
-- url     : https://prove2.me/submissions/8379cd2a-7f8c-409a-9857-0ac4403a34dd

import Definitions.hex_e9.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w212

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W212 = true := by decide +kernel
