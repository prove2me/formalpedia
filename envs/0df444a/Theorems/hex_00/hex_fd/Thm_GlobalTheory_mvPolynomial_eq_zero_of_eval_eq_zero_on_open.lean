-- Prove2me | Theorems.hex_00.hex_fd.Thm_GlobalTheory_mvPolynomial_eq_zero_of_eval_eq_zero_on_open
-- name    : GlobalTheory.mvPolynomial_eq_zero_of_eval_eq_zero_on_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:04.459334+00:00
-- url     : https://prove2.me/theorems/00fdf7af-afba-5188-856a-2c21940d5163
-- title:
--   Global Theory: mv Polynomial eq zero of eval eq zero on open
-- statement:
--   The Global Theory construction uses the mv Polynomial eq zero of eval eq zero on open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfEvalEqZeroOnOpen.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfEvalEqZeroOnOpen.lean#L39-L52

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory

theorem GlobalTheory.mvPolynomial_eq_zero_of_eval_eq_zero_on_open {σ : Type*} [Fintype σ]
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (p : MvPolynomial σ ℝ)
    (hp : ∀ x ∈ U, eval x p = 0) : p = 0 := by sorry
