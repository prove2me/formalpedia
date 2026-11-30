-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_4_7
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:54:00.465268+00:00
-- url     : https://prove2.me/submissions/6bc380f5-9313-48cd-bc45-98941032f996

import Definitions.hex_61.hex_b9.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_07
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


theorem _root_.solution : Certified phase0 input0 output0 4 7 phase0_mdual_4_7  := by
  decide +kernel


