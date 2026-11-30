-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_0_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:18:06.021661+00:00
-- url     : https://prove2.me/submissions/38d82898-82fa-4635-9e18-5cd364e82bf5

import Definitions.hex_13.hex_b0.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_01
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


theorem _root_.solution : Certified phase0 input0 output0 0 1 phase0_mdual_0_1  := by
  decide +kernel


