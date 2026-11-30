-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_2_7
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:40:54.442485+00:00
-- url     : https://prove2.me/submissions/cccb20c3-d6b9-457a-a44f-f8df0e171c8b

import Definitions.hex_68.hex_38.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_07
import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


open SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false


theorem _root_.solution : Certified phase0 input0 output0 2 7 phase0_mdual_2_7  := by
  decide +kernel


