-- Prove2me | Theorems.hex_24.hex_fa.Thm_GlobalTheory_FlagPoly_linForm_pow_eq_sum_monomial
-- name    : GlobalTheory.FlagPoly.linForm_pow_eq_sum_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:36:59.737407+00:00
-- url     : https://prove2.me/theorems/24fa7c85-370f-449a-bb99-417ca4304d27
-- title:
--   Flag Poly: lin Form pow eq sum monomial
-- statement:
--   The Flag Poly construction uses the lin Form pow eq sum monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormPowEqSumMonomial.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormPowEqSumMonomial.lean#L10-L20

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly

theorem GlobalTheory.FlagPoly.linForm_pow_eq_sum_monomial {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℝ) (d : ℕ) :
    (∑ x : σ, a x • (X x : MvPolynomial σ ℝ)) ^ d =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset σ) d,
        ((Nat.multinomial Finset.univ m : ℝ) * ∏ x, a x ^ m x) • (monomial m 1 : MvPolynomial σ ℝ) := by sorry
