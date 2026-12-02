-- Prove2me | solution 1 for GlobalTheory.T.block_form_curve_class_degree_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:13:11.352391+00:00
-- url     : https://prove2.me/submissions/0a05120f-7d8d-4add-885b-4884a3feb45d

import Mathlib
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_37.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSumStatement
import Theorems.hex_2b.hex_1a.Thm_GlobalTheory_FlagCurve_blk_curve_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), 1 ≤ j → j < N → ∑ τ : ι, formDeg (blkForm j τ * toForm (curveCl ι N j)) = (1 / (j : ℝ) - 1 / ((N : ℝ) - j)) * ∑ τ : ι, formDeg (toForm (pLow j τ 1 * curveCl ι N j) : FormPol ι N) := by
  first | exact @GlobalTheory.FlagCurve.blk_curve_main | exact GlobalTheory.FlagCurve.blk_curve_main | (intros; apply GlobalTheory.FlagCurve.blk_curve_main <;> assumption)
end _root_.GlobalTheory.T
