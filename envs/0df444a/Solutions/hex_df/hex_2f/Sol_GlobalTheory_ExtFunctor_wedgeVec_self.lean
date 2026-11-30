-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.wedgeVec_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:21.958271+00:00
-- url     : https://prove2.me/submissions/7581f6a7-e063-4a01-8296-c9b847a09439

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_72.hex_12.Thm_GlobalTheory_ExtFunctor_wedgeVec_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (v : Fin m → ℂ) (w : Ext m) : wedgeVec v (wedgeVec v w) = 0 := by
  have h := wedgeVec_comm v v w
  funext S
  have h2 := congrFun h S
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linear_combination h2 / 2
end GlobalTheory.ExtFunctor
