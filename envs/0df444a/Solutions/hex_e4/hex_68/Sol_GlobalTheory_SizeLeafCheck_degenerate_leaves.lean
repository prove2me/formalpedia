-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.degenerate_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:21:06.339404+00:00
-- url     : https://prove2.me/submissions/eabd74cc-d39e-4a8a-9485-329973f95222

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
import Theorems.hex_d5.hex_6e.Thm_GlobalTheory_SizeLeafCheck_degenerate_numbers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Indef Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.SizeLeafCheck
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.SizeLeafCheck
theorem _root_.solution (O : FunData K Df) (C b : ℝ) (hC : 1 ≤ C) (hb : 1 ≤ b) :
    PrimePowerModuliSumBound (degenerate O) C b ∧ LeafCS (degenerate O) b ∧ LeafWt (degenerate O) C b := by
  obtain ⟨h1, h2, h3⟩ := degenerate_numbers O C b
  have hl : 0 ≤ Real.log b := Real.log_nonneg hb
  refine ⟨⟨fun q hq => absurd hq (Finset.notMem_empty q), by rw [h1, h2]; norm_num⟩, ?_, ?_⟩
  · unfold LeafCS; rw [h3]; positivity
  · refine ⟨le_refl _, ?_, ?_⟩
    · show (1 : ℝ) ≤ C * b
      nlinarith
    · show Real.log 1 ≤ C * Real.log b
      rw [Real.log_one]; positivity
end GlobalTheory.SizeLeafCheck
