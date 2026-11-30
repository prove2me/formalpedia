-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w114
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:10.586124+00:00
-- url     : https://prove2.me/submissions/c71a45bf-6d3d-46fa-961b-2cbae46df857

import Definitions.hex_e3.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w114

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW114 = true := by decide +kernel
