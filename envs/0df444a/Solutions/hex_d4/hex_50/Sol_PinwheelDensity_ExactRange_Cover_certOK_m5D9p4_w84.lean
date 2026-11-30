-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w84
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:27:03.284897+00:00
-- url     : https://prove2.me/submissions/784459df-0b81-494e-893b-84879888ad19

import Definitions.hex_2f.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w84

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W84 = true := by decide +kernel
