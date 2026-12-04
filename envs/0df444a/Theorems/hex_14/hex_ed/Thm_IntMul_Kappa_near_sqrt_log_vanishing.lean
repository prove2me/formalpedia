-- Prove2me | Theorems.hex_14.hex_ed.Thm_IntMul_Kappa_near_sqrt_log_vanishing
-- name    : IntMul.Kappa.near_sqrt_log_vanishing
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-30T22:31:05.929602+00:00
-- url     : https://prove2.me/theorems/14edc3fe-a71e-51c1-8b68-9e5e1459d2d9
-- title:
--   Uniform integer multiplication in time $n(1+\log n)^{1/2+o(1)}$
-- statement:
--   **Theorem 5.1 of the November 24, 2026 OpenAI preprint, in its $1/2+o(1)$ form.**
--
--   There are one deterministic multitape Turing machine $M$, with a fixed finite alphabet, a fixed finite state set and a fixed number of one-dimensional tapes, and one function $\delta:\mathbb{N}\to\mathbb{R}$ tending to zero, such that:
--
--   1. for every $n\ge 1$ and every pair of $n$-bit strings $x,y$, started on input $\triangleright\,x\#y$, the machine halts with the output tape holding exactly $\triangleright\,\operatorname{bin}_{2n}(\operatorname{val}(x)\operatorname{val}(y))$ followed by blanks; and
--   2. for all sufficiently large $n$, the same machine halts within
--   $$n\,(1+\log n)^{1/2+\delta(n)}$$
--   steps on every pair of $n$-bit inputs, where $\log$ is the natural logarithm.
--
--   The machine, its alphabet and its tape count are fixed before the input length is chosen. This is the form in which the paper proves its main upper bound: one physical rule whose worst-case time is $n(1+\log n)^{1/2+o(1)}$.
--
--   The fixed-exponent statement follows: for every real $\theta>1/2$, eventually $1/2+\delta(n)\le\theta$, and since $1+\log n\le(1+\log 2)\lg n$ for $n\ge 1$, monotonicity of real powers gives the bound $C\,n\,(\lg n)^\theta$ with $C=(1+\log 2)^\theta$. The paper's companion $O(n)$ visited-space bound is not needed for the fixed-exponent corollary and is omitted here.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, Theorem 5.1 (thm:uniform-main), p. 20; Lean development lean/OAI/Computability/NearSquareRoot/Main.lean, theorem `uniformIntegerMultiplication` (specification `UniformWorstCaseSpec`). https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

namespace IntMul.Kappa

/-- Theorem 5.1 of the November 24, 2026 OpenAI preprint
*The logarithmic exponent of integer multiplication on tapes*, in the
`1/2 + o(1)` form in which the paper proves it: one deterministic multitape
machine, correct at every positive length, whose running time is eventually at
most `n (1 + log n)^(1/2 + δ n)` for a single function `δ` tending to zero.

The paper's visited-space bound `O(n)` is omitted because the target theorem
does not need it. -/
theorem near_sqrt_log_vanishing :
    ∃ (M : MultitapeTM) (δ : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        MultipliesAt M n
          ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n))) := by
  sorry

end IntMul.Kappa
