-- Prove2me | solution 1 for GlobalTheory.JointHarm.ListShape.disj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:59:48.616627+00:00
-- url     : https://prove2.me/submissions/56328a47-2553-464a-94e8-cdd09465ecd8

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Theorems.hex_f3.hex_44.Thm_GlobalTheory_JointHarm_ListShape_posFn_eq_zero
import Theorems.hex_fb.hex_31.Thm_GlobalTheory_JointHarm_ListShape_negFn_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ListShape
namespace GlobalTheory.JointHarm.ListShape
theorem _root_.solution {x y : List ℤ} {n : ℕ} (h : x.length + y.length ≤ n) (i : Fin n) :
    posFn x i = 0 ∨ negFn y i.rev = 0 := by
  have hn := i.isLt
  by_cases hi : x.length ≤ (i : ℕ)
  · exact Or.inl (posFn_eq_zero hi)
  · right
    apply negFn_eq_zero
    rw [Fin.val_rev]
    omega
end GlobalTheory.JointHarm.ListShape
