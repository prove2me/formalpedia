-- Prove2me | solution 2 for SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_2_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:27:52.119917+00:00
-- url     : https://prove2.me/submissions/fd7d1a5e-d886-46cb-b32f-b3f7a5d0ffa9

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_a4.hex_c8.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalData
import Definitions.hex_12.hex_d6.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range

namespace SensitivityUnaryWarmGlobalNumeric
end SensitivityUnaryWarmGlobalNumeric


open SensitivityUnaryWarmGlobalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 2 9 prices_2_9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 9) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
