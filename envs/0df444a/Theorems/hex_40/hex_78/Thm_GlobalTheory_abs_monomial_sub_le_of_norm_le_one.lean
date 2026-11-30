-- Prove2me | Theorems.hex_40.hex_78.Thm_GlobalTheory_abs_monomial_sub_le_of_norm_le_one
-- name    : GlobalTheory.abs_monomial_sub_le_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:00.629864+00:00
-- url     : https://prove2.me/theorems/4078a564-a8a5-4d8d-bc20-cacc086e47f4
-- title:
--   Global Theory: abs monomial sub le of norm le one
-- statement:
--   The Global Theory construction uses the abs monomial sub le of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBound.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBound.lean#L28-L43

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBound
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

theorem GlobalTheory.abs_monomial_sub_le_of_norm_le_one {σ : Type} [Fintype σ] [DecidableEq σ] (m : σ →₀ ℕ)
    (a b : σ → ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |∏ i, a i ^ m i - ∏ i, b i ^ m i| ≤ ((∑ i, m i : ℕ) : ℝ) * ‖a - b‖ := by sorry
