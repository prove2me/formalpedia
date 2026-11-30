-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.stmtPadic_of_stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:41.606393+00:00
-- url     : https://prove2.me/submissions/bf2125e8-0d60-415a-a495-50ea23379675

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
namespace GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
theorem _root_.solution (h : Stmt) : PadicComplexThreeCases := by
  intro l hl
  have h1 : (1 : ℝ≥0) < (l : ℝ≥0) := by exact_mod_cast hl.out.one_lt
  have h0 : (0 : ℝ≥0) < (l : ℝ≥0) := lt_trans zero_lt_one h1
  refine h _ _ _ ?_ ?_
  · rw [PadicComplex.valuation_p]; positivity
  · rw [PadicComplex.valuation_p, div_lt_one h0]; exact h1
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
