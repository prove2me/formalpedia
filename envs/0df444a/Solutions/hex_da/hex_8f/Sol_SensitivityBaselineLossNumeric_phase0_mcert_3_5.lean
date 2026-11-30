-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_3_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:42:58.921951+00:00
-- url     : https://prove2.me/submissions/6b803292-743e-4cf8-96fc-206f166c4c08

import Definitions.hex_1b.hex_09.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_05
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


theorem _root_.solution : Certified phase0 input0 output0 3 5 phase0_mdual_3_5  := by
  decide +kernel


