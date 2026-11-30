-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:36.908207+00:00
-- url     : https://prove2.me/submissions/48349674-868f-4268-9f98-2fdb4db2f5f1

import Definitions.hex_51.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m4D8_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W10 = true := by decide +kernel
