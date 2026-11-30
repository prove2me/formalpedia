-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_4_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:55:53.806296+00:00
-- url     : https://prove2.me/submissions/f1dd3a42-c1d2-432d-969c-672142402ef7

import Definitions.hex_7f.hex_ab.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_09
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


theorem _root_.solution : Certified phase0 input0 output0 4 9 phase0_mdual_4_9  := by
  decide +kernel


