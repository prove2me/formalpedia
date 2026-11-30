-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:05.299038+00:00
-- url     : https://prove2.me/submissions/f4eeb52c-e0ee-4c82-80da-fa957d052838

import Definitions.hex_a9.hex_00.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W40 = true := by decide +kernel
