-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:18.716781+00:00
-- url     : https://prove2.me/submissions/15974caf-4028-4979-9526-647d3f9905cb

import Definitions.hex_60.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W33 = true := by decide +kernel
