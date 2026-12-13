-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.176632+00:00
-- url     : https://prove2.me/submissions/eb26c9e3-e39a-4dfb-8d96-e48e64a862fc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d1.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4D9_w20
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W20 = true := by
  first | rfl | decide
