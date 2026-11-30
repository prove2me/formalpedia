-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.degenerate_numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:45.395315+00:00
-- url     : https://prove2.me/submissions/f33461f3-ca9f-4c9c-91ae-4dd5af2a37fc

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism.L2.Indef Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.SizeLeafCheck
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.SizeLeafCheck
theorem _root_.solution (O : FunData K Df) (C b : ℝ) :
    (degenerate O).PPF C b = 0 ∧ (degenerate O).Sig0 C b = 0 ∧ (degenerate O).cS = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [FunData.PPF, degenerate]
  · unfold FunData.Sig0; exact Finset.sum_empty
  · unfold FunData.cS; exact Finset.sum_empty
end GlobalTheory.SizeLeafCheck
