-- Prove2me | solution 1 for GlobalTheory.T.unitaryToroidalSeparation_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T12:08:44.972181+00:00
-- url     : https://prove2.me/submissions/004d87bd-fbc6-4929-96e6-3c79c0136b70

import Mathlib
import Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToroidalSeparationOfBase
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_78.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToroidalSeparationOfBaseStatement
import Theorems.hex_47.hex_39.Thm_GlobalTheory_UPoincTop_uStB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UChart
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UStB := by
  first | exact @GlobalTheory.UPoincTop.uStB | exact GlobalTheory.UPoincTop.uStB | (intros; apply GlobalTheory.UPoincTop.uStB <;> assumption)
end _root_.GlobalTheory.T
