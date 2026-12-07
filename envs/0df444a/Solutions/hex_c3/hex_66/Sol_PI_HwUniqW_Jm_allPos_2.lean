-- Prove2me | solution 2 for PI.HwUniqW.Jm_allPos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:59.148357+00:00
-- url     : https://prove2.me/submissions/e11f982a-9f4b-46f5-81bf-ab9aea5fc773

import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.HwUniqW
open PI.UpqRep
variable {k r : ℕ}
theorem solution : Jm (allPos k) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
