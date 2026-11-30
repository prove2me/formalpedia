-- Prove2me | Theorems.hex_30.hex_b8.Thm_GlobalTheory_T_polynomial_lipschitz_coefficient_bound
-- name    : GlobalTheory.T.polynomial_lipschitz_coefficient_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:11.756024+00:00
-- url     : https://prove2.me/theorems/30b83fa2-e397-4852-8003-5441d3b381c1
-- title:
--   T: polynomial lipschitz coefficient bound
-- statement:
--   The T construction uses the polynomial lipschitz coefficient bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBound
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_lipschitz_coefficient_bound : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ), ∃ n : ℝ, 0 ≤ n ∧ ∀ (P : MvPolynomial σ ℝ) (c : ℝ) (a b : σ → ℝ), P.totalDegree ≤ d → (∀ m, |P.coeff m| ≤ c) → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |eval a P - eval b P| ≤ n * c * ‖a - b‖ := by sorry
