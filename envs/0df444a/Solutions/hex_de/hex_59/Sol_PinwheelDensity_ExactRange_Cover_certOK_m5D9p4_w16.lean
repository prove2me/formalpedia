-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:24.138978+00:00
-- url     : https://prove2.me/submissions/d8d0facb-65a4-4d0b-99bf-b9e345589540

import Definitions.hex_02.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W16 = true := by decide +kernel
