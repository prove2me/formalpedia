-- Prove2me | solution 1 for Formalism.BranchingDeterminantCap.bmF_lastW_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T21:02:15.902289+00:00
-- url     : https://prove2.me/submissions/ba12891c-2fc4-40d7-bcdf-6925d04b887b

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
namespace Formalism.BranchingDeterminantCap
theorem _root_.solution {n : ℕ} (a s : Fin n) : lastW n (a.castSucc, s) = 0 := by
  exact if_neg (Fin.castSucc_ne_last a)
end Formalism.BranchingDeterminantCap
