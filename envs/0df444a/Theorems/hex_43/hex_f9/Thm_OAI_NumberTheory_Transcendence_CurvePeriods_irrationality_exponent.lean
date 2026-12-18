-- Prove2me | Theorems.hex_43.hex_f9.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_irrationality_exponent
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:15.024311+00:00
-- url     : https://prove2.me/theorems/43f97267-112e-560c-a190-0a46059ffa87
-- title:
--   Every irrational real curve period has irrationality exponent two
-- statement:
--   "Let $F$ be the field generated over $\overline{\mathbb Q}$ by iterated integrals along paths with algebraic endpoints on smooth affine curves over $\overline{\mathbb Q}$. Every irrational real element of $F$ has irrationality exponent two." (Scope, lean/docs/382.md.)
--
--   For every real number $\xi$ that is irrational and lies in `curvePeriodField` (as the complex number $\xi$), the supremum, in the extended reals, of the set of $w \in \mathbb R$ for which there are infinitely many natural numbers $n$ with an integer $m$ such that $\xi \ne m/n$ and $|\xi - m/n| < n^{-w}$ is $2$. That is, the irrationality exponent of $\xi$ is $2$: the fractions $m/n$ are not required to be in lowest terms.
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/CurvePeriodApproximation.lean` at commit 0a7d702 (Apache License 2.0), the theorem `irrationality_exponent`, published here verbatim apart from its docstring ("Every irrational real element of the curve-period field has irrationality exponent 2."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: irrationality exponent two); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodApproximation.lean, Apache License 2.0

import Definitions.hex_12.hex_e0.Def_OAICurvePeriodField
import Mathlib.NumberTheory.Real.Irrational

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem irrationality_exponent (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in Filter.atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods
