-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:13.726885+00:00
-- url     : https://prove2.me/submissions/6246f9e4-c125-45ee-a338-afd4e1412ed3

import Definitions.hex_34.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W39 = true := by decide +kernel
