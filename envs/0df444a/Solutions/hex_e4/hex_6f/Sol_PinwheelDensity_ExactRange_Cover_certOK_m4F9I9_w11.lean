-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.334763+00:00
-- url     : https://prove2.me/submissions/b219aa9d-4264-4a80-aff4-0c0c5b0be98d

import Definitions.hex_3e.hex_86.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W11 = true := by decide +kernel
