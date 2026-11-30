-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.872364+00:00
-- url     : https://prove2.me/submissions/1f2aa36d-e129-4b2a-9917-1b9c0e163e06

import Definitions.hex_e8.hex_bb.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W2 = true := by decide +kernel
