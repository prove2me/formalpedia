-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_1_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:37:28.525376+00:00
-- url     : https://prove2.me/submissions/c6f71251-0cb9-4480-b866-b2833eb88a08

import Definitions.hex_a6.hex_99.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M01_05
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


theorem _root_.solution : Certified phase0 input0 output0 1 5 phase0_mdual_1_5  := by
  decide +kernel


