-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:14.699464+00:00
-- url     : https://prove2.me/submissions/6c772dc9-223e-4a59-8031-b87ee136fc38

import Definitions.hex_58.hex_ec.Def_PinwheelDensity_ExactRange_Cert_m4D9_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W53 = true := by decide +kernel
