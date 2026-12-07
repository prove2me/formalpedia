-- Prove2me | solution 2 for DensInertW.Sub.hfL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:13.259865+00:00
-- url     : https://prove2.me/submissions/835558e3-e043-4979-ad92-b95ae4c2578c

import Definitions.hex_96.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_AnisoPeelAlt
import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_FinrankInfKerAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module
open DensInertW DensInertW.Sub
variable {L : Type} [Field L]
variable {n : ℕ} {q : ℕ} {M : Matrix (Fin n) (Fin n) L}
theorem solution (y x : Fin n → L) : hfL q M y x = hf q M x y := by 
  rfl
