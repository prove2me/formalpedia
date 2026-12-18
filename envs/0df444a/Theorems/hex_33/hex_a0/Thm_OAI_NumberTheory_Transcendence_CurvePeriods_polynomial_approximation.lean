-- Prove2me | Theorems.hex_33.hex_a0.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_polynomial_approximation
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:23:34.517026+00:00
-- url     : https://prove2.me/theorems/33a09188-ff91-5333-8ac9-c41c0389fd8d
-- title:
--   Integer polynomials at a transcendental real curve period have minimum |P(ξ)| equal to H^(-d+o(1))
-- statement:
--   "For a transcendental real $x$ in $F$, including $x=\pi$, the minimum of $|P(x)|$ over nonzero integer polynomials of degree at most $d\ge1$ and coefficient height at most $H$ is $H^{-d+o(1)}$." (Scope, lean/docs/382.md.)
--
--   Let $\xi$ be a real number that is transcendental over $\mathbb Q$ and lies in `curvePeriodField`, let $d \ge 1$ be a natural number and $\varepsilon > 0$. Then for all sufficiently large real $H$ both hold: (1) every nonzero polynomial $P \in \mathbb Z[X]$ of degree at most $d$ whose largest coefficient in absolute value (`supNorm`) is at most $H$ satisfies $H^{-d-\varepsilon} \le |P(\xi)|$; and (2) some nonzero $P \in \mathbb Z[X]$ of degree at most $d$ and `supNorm` at most $H$ satisfies $|P(\xi)| \le H^{-d+\varepsilon}$.
--
--   Formalization note: "coefficient height at most $H$" is read as the largest absolute value of a coefficient. The $o(1)$ in the exponent is expressed by the $\varepsilon$ and "for all sufficiently large $H$".
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/CurvePeriodApproximation.lean` at commit 0a7d702 (Apache License 2.0), the theorem `polynomial_approximation`, published here verbatim apart from its docstring ("The minimum of |P(ξ)| for nonzero integer polynomials of degree at most d and coefficient norm at most H is H^(-d + o(1))."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: H^(-d+o(1))); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodApproximation.lean, Apache License 2.0

import Definitions.hex_12.hex_e0.Def_OAICurvePeriodField
import Mathlib.Analysis.Polynomial.Norm

open Filter Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem polynomial_approximation (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField)
    (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval ξ P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval ξ P| ≤ H ^ (-(d : ℝ) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods
