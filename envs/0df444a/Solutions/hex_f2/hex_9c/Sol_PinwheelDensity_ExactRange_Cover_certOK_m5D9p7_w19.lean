-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.684169+00:00
-- url     : https://prove2.me/submissions/906ab898-4e5a-4364-ab66-ce0edb8a9d3c

import Definitions.hex_9e.hex_45.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W19 = true := by decide +kernel
