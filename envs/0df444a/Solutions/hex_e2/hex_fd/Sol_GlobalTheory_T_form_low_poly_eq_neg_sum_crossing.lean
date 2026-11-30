-- Prove2me | solution 1 for GlobalTheory.T.form_low_poly_eq_neg_sum_crossing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:46.238804+00:00
-- url     : https://prove2.me/submissions/08c98bff-3bde-4117-8d88-2b026e88672e

import Mathlib
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossing
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Theorems.hex_29.hex_a0.Thm_GlobalTheory_FlagCurve_toForm_pLow_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι), (toForm (pLow j τ 1 : Pol ι N) : FormPol ι N) = -∑ s ∈ (crSet ι N j).filter (fun s => s.1 = τ), X s := by
  first | exact @GlobalTheory.FlagCurve.toForm_pLow_one | exact GlobalTheory.FlagCurve.toForm_pLow_one | (intros; apply GlobalTheory.FlagCurve.toForm_pLow_one <;> assumption)
end _root_.GlobalTheory.T
