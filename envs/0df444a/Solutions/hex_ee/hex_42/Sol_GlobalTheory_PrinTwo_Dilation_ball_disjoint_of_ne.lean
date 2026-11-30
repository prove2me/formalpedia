-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.ball_disjoint_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:48.706326+00:00
-- url     : https://prove2.me/submissions/78d03343-7000-46c6-8fd2-43aec2a6d793

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_41.hex_c3.Thm_GlobalTheory_PrinTwo_Dilation_ball_eq_of_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution {c c' : k} {r : kˣ} (h : ball c r ≠ ball c' r) : Disjoint (ball c r) (ball c' r) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact h ((ball_eq_of_mem hz).symm.trans (ball_eq_of_mem hz'))
end GlobalTheory.PrinTwo.Dilation
