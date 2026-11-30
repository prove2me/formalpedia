-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:58.797171+00:00
-- url     : https://prove2.me/submissions/4056d79b-c34d-47fa-9b19-0dcec80d9852

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
import Theorems.hex_a6.hex_36.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_herm_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
theorem _root_.solution (A : Matrix n n ℂ) (hA : A.IsHermitian) (a : n → ℂ) :
    (star a ⬝ᵥ (A *ᵥ a)).im = 0 := by
  have h := congrArg Complex.im (herm_swap A hA a a)
  simp at h
  linarith
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
