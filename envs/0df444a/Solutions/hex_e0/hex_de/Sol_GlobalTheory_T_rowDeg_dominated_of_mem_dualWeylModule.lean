-- Prove2me | solution 1 for GlobalTheory.T.rowDeg_dominated_of_mem_dualWeylModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:43:16.078317+00:00
-- url     : https://prove2.me/submissions/18165d6f-bf7b-4125-9c9b-2a60dc76ad66

import Mathlib
import Definitions.hex_ab.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowDegDominatedOfMemDualWeylModule
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_65.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowDegDominatedOfMemDualWeylModuleStatement
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_Alc_rowDeg_dominated_of_mem_dualWeyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (N : ℕ) (ν : Fin N → ℕ), ∀ f ∈ dualWeyl k N N ν, ∀ m ∈ f.support, (∀ j : ℕ, (∑ a : Fin N with a.val < j, rowDeg m a) ≤ ∑ a : Fin N with a.val < j, ν a) ∧ ∑ a, rowDeg m a = ∑ a, ν a := by
  first | exact @GlobalTheory.Alc.rowDeg_dominated_of_mem_dualWeyl | exact GlobalTheory.Alc.rowDeg_dominated_of_mem_dualWeyl | (intros; apply GlobalTheory.Alc.rowDeg_dominated_of_mem_dualWeyl <;> assumption)
end _root_.GlobalTheory.T
