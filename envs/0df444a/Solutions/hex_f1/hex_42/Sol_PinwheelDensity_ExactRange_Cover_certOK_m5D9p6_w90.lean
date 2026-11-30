-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w90
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:26:23.738048+00:00
-- url     : https://prove2.me/submissions/4e36e7b2-33da-4c0b-a0ee-3e62052cc7a8

import Definitions.hex_97.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w90

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W90 = true := by decide +kernel
