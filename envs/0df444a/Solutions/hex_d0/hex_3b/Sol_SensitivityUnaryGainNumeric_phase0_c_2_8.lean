-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.phase0_c_2_8
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:12:24.296776+00:00
-- url     : https://prove2.me/submissions/722815de-efb7-460b-bdcf-5af14a096859

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_75.hex_9f.Def_Sensitivity214439_Phase0_Solutions_UnaryGainFast
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


/-! Exact unary C(2,8) certificate.  Closed arithmetic is checked by the kernel. -/
open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.solution :
    warmCheckFast phase0 SensitivityLiteralRay.rayData 2 8
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 2 8) = true  := by
  decide +kernel


