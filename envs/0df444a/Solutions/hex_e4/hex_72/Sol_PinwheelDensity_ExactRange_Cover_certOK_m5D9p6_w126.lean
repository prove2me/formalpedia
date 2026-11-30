-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w126
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:57.361951+00:00
-- url     : https://prove2.me/submissions/a935508d-8c7a-49f4-a710-7fc1d719cd40

import Definitions.hex_7c.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w126

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W126 = true := by decide +kernel
