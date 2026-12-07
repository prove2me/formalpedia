-- Prove2me | solution 2 for SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_2_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:29:46.814748+00:00
-- url     : https://prove2.me/submissions/fcca66a3-edce-4a69-bf62-80850d73aa6a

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
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 2 11 prices_2_11
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 11) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
