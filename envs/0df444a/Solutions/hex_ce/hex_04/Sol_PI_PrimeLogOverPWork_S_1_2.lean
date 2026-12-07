-- Prove2me | solution 2 for PI.PrimeLogOverPWork.S_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:15.094226+00:00
-- url     : https://prove2.me/submissions/2c19eb57-0257-440b-b57f-da7ca431794c

import Definitions.hex_93.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MertensLogSum_LogFactorialEqSumLog
import Definitions.hex_92.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MertensLogSum_SLeOfBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PrimeLogOverPWork
open Finset
theorem solution : S 1 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
