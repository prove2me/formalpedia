-- Prove2me | solution 1 for SensitivityLocalNumeric.phase0_jcert_6_6_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:16:57.204523+00:00
-- url     : https://prove2.me/submissions/ff9e9ddf-6192-495c-899f-7e75d3255b34

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_41.hex_9f.Def_Sensitivity214439_Phase0_Solutions_LocalNumericCertificatesCore
import Definitions.hex_0a.hex_5e.Def_Sensitivity214439_Phase0_Solutions_LocalNumericData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityLocalNumeric
end SensitivityLocalNumeric


open SensitivityLocalNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false


theorem _root_.solution :
    JointCertified phase0 input0 SensitivityLiteralRay.image0Data 6 6 9 (p0 6 9) (j0 6 6 9)  := by
  decide +kernel


