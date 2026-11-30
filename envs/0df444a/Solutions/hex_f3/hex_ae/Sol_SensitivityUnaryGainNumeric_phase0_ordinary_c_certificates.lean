-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.phase0_ordinary_c_certificates
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:28:50.120126+00:00
-- url     : https://prove2.me/submissions/30c04fb1-c3fe-4176-9d79-3e58694a753d

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open SensitivityUnaryGainNumeric


theorem _root_.solution (i j : Fin 12) (hij : i ≤ j) (hj : j.val < 5) :
    ordinaryCheck SensitivityLiteralRay.rayData i j
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 i.val j.val)  := by
  revert i j
  decide +kernel


