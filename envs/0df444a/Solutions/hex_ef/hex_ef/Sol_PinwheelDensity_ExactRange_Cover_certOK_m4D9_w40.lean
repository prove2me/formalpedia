-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:19:31.446478+00:00
-- url     : https://prove2.me/submissions/a5e0fd5b-1d2b-4ce9-b2e2-a2449d2c4000

import Definitions.hex_df.hex_67.Def_PinwheelDensity_ExactRange_Cert_m4D9_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W40 = true := by decide +kernel
