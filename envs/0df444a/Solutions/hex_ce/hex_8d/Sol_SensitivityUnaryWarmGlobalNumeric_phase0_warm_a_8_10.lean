-- Prove2me | solution 1 for SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_8_10
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:24:11.327729+00:00
-- url     : https://prove2.me/submissions/5522581c-ff55-4408-9106-7be27b7c3cfc

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_a4.hex_c8.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalData
import Definitions.hex_12.hex_d6.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityUnaryWarmGlobalNumeric
end SensitivityUnaryWarmGlobalNumeric


open SensitivityUnaryWarmGlobalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.solution :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 8 10 prices_8_10
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 8 10) = true  := by
  decide +kernel


