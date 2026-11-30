-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:01.362066+00:00
-- url     : https://prove2.me/submissions/5a984cf8-8bdd-4673-af9d-5e82d92b2f76

import Definitions.hex_3c.hex_73.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W27 = true := by decide +kernel
