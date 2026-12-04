-- Prove2me | solution 1 for GlobalTheory.LowIrr.blockOp_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:07:31.326762+00:00
-- url     : https://prove2.me/submissions/4ff0e680-86a8-4ffb-9cec-d39d3247a761

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr
namespace GlobalTheory.LowIrr
theorem _root_.solution (P Q R S : ℕ) (i : Fin (R + S)) :
    blockOp P Q R S i i = GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) i i := if_pos Iff.rfl
end GlobalTheory.LowIrr
