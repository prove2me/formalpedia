-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:40.727601+00:00
-- url     : https://prove2.me/submissions/7fdad2b8-d07d-44f8-9609-f0c76cf3128c

import Definitions.hex_2e.hex_45.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W10 = true := by decide +kernel
