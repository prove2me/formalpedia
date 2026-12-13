-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w104
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:38.173345+00:00
-- url     : https://prove2.me/submissions/d68dcdf5-e487-4b6f-a55c-cc935378ec4c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a0.hex_3f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w104
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW104 = true := by
  first | rfl | decide
