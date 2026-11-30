-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_2_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:40:38.367529+00:00
-- url     : https://prove2.me/submissions/cfb91460-ef85-4a1f-985d-319493d8296a

import Definitions.hex_23.hex_1e.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_06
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


theorem _root_.solution : Certified phase0 input0 output0 2 6 phase0_mdual_2_6  := by
  decide +kernel


