-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.715978+00:00
-- url     : https://prove2.me/submissions/f0391475-bad3-49b6-a32b-dcf7495db104

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_df.hex_67.Def_PinwheelDensity_ExactRange_Cert_m4D9_w40
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W40 = true := by
  first | rfl | decide
