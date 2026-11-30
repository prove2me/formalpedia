-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:01:17.33649+00:00
-- url     : https://prove2.me/submissions/878bf0f7-7f3a-4136-b181-88b7f160ef55

import Definitions.hex_1d.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W33 = true := by decide +kernel
