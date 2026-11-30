-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:00.227231+00:00
-- url     : https://prove2.me/submissions/56cb87b2-72bc-4a35-9f56-963f0e171d21

import Definitions.hex_97.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4D9_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W46 = true := by decide +kernel
