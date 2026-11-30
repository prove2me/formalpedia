-- Prove2me | Theorems.hex_05.hex_42.Thm_GlobalTheory_T_lineChern_weightNormSq_eq_vertForm_add_horizForm
-- name    : GlobalTheory.T.lineChern_weightNormSq_eq_vertForm_add_horizForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:16.036822+00:00
-- url     : https://prove2.me/theorems/0542c06f-7705-5c9e-8cec-593c46e47455
-- title:
--   T: line Chern weight Norm Sq eq vert Form add horiz Form
-- statement:
--   The T construction uses the line Chern weight Norm Sq eq vert Form add horiz Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureAllFormulaStatement.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureAllFormulaStatement.lean#L8-L17

import Mathlib
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_ed.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lineChern_weightNormSq_eq_vertForm_add_horizForm : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, (∀ i ξ η, curv (lineGram H π A i) y ξ η () () =
      curvDiag H π e i y ξ η - ∑ l ∈ Finset.Ioi i, thetaSq H π e l i y ξ η
        + ∑ l ∈ Finset.Iio i, thetaSq H π e i l y ξ η) →
    ∀ (lam : Fin n → ℝ) ξ η, lineChern (weightNormSq H π A lam) y ξ η =
      vertForm H π e lam y ξ η + horizForm H π e lam y ξ η := by sorry
