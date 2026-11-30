-- Prove2me | Theorems.hex_26.hex_3e.Thm_GlobalTheory_abs_prod_sub_prod_le_sum_of_le_one
-- name    : GlobalTheory.abs_prod_sub_prod_le_sum_of_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:45.411658+00:00
-- url     : https://prove2.me/theorems/263e0d90-4b72-424a-bb81-3539ebe3ec2c
-- title:
--   Global Theory: abs prod sub prod le sum of le one
-- statement:
--   The Global Theory construction uses the abs prod sub prod le sum of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBound.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBound.lean#L9-L26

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

theorem GlobalTheory.abs_prod_sub_prod_le_sum_of_le_one {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by sorry
