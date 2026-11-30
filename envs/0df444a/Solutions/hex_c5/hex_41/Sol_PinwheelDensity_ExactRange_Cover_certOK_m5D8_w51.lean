-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:28.160134+00:00
-- url     : https://prove2.me/submissions/6c4ff79c-e30d-4d87-88a1-8449b672a4df

import Definitions.hex_e0.hex_45.Def_PinwheelDensity_ExactRange_Cert_m5D8_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W51 = true := by decide +kernel
