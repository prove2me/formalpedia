-- Prove2me | Theorems.hex_02.hex_5e.Thm_ShortPathDequant_corollary_4_7
-- name    : ShortPathDequant.corollary_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:18.468735+00:00
-- url     : https://prove2.me/theorems/025e6154-38f1-5b10-b23c-e0285571a13c
-- title:
--   Explicit exponent for weighted MAX-$k$-CSP at $\eta=1/2$
-- statement:
--   For every weighted MAX-$k$-CSP instance, an optimum assignment can be found with high probability in time $2^{(1-c)n+o(n)}$ with
--   $$c\ \ge\ \frac1{2\ln2}\cdot\frac1{\Lambda_{\max}^2k^2D}\Bigl(\frac{|H_{\min}|}W\Bigr)^2\ \ge\ \frac1{2\ln2}\cdot\frac1{2^{2k}k^2D}\Bigl(\frac{|H_{\min}|}W\Bigr)^2.$$
--   Precisely, there is $f=o(n)$ depending only on $k$ with the following property. For every instance with at least one constraint and every $\delta\in(0,1/2)$, the algorithm of Theorem C.3 at $\eta=1/2$, run with $\mathrm{SearchBounded}(\cdot,\delta)$, outputs an optimum assignment within $2^{(1-c)n+f(n)}/\delta^2$ steps with probability at least $1-\delta$. Here $c$ is the exponent of Theorem 4.5 at $\eta=1/2$. Both inequalities of the chain hold. The algorithm is not given $H_{\min}$.
--
--   This is the explicit form behind the introduction's Theorem 1.2. The constant $1/(2\ln2)\ge0.72134$ improves on the corresponding quantum exponent.
--
--   Differences from the source:
--   - reading: an optimum assignment can be found with high probability (no known-optimum assumption is printed) → the algorithm of Theorem C.3 at η = 1/2 with SearchBounded(·, δ), not given H_min, succeeds with probability ≥ 1 − δ within 2^{(1−c)n+f(n)}/δ² steps for every δ ∈ (0, 1/2), with f independent of δ; reason: the printed corollary carries no known-optimum hypothesis and Remark 4.6/Appendix C remove it; SearchBounded's time grows like ln(2/δ)/δ ≤ 2/δ², so this covers every constant failure probability and every 2^{−o(n)}
--   - encoding: time 2^{(1−c)n+o(n)} with c ≥ c₀ ≥ c₁ → time with c the exponent of Theorem 4.5 at η = 1/2, together with the inequalities c ≥ c₀ and c₀ ≥ c₁; reason: states the printed chain clause by clause; implies time 2^{(1−c₀)n+o(n)}
--   - encoding: every weighted MAX-k-CSP instance → instances with m ≥ 1 constraints; reason: Σ, D, Λ_max and θ_η are undefined (0/0, empty maximum) when m = 0; the condition only excludes these undefined cases
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Corollary 4.7, p. 21 (PDF 23)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Corollary 4.7** (Explicit consequence for weighted MAX-k-CSP), arXiv:2604.12131v1,
p. 21 (PDF 23).

Fix `k`. There is `f = o(n)` such that for every weighted MAX-k-CSP instance with `m ≥ 1`
constraints on `n` variables:
* for every failure probability `δ ∈ (0, 1/2)`, the algorithm of Theorem C.3 at `η = 1/2` with
  `SearchBounded(·, δ)` (which does not read `H_min`) outputs an optimum assignment within
  `2^{(1−c)n + f(n)}/δ²` steps with probability at least `1 − δ`, where `c` is the exponent of
  Theorem 4.5 at `η = 1/2`;
* `c ≥ (1/(2 ln 2)) · (1/(Λ_max² k² D)) · (|H_min|/W)²`;
* `(1/(2 ln 2)) · (1/(Λ_max² k² D)) · (|H_min|/W)² ≥ (1/(2 ln 2)) · (1/(2^{2k} k² D)) · (|H_min|/W)²`. -/
theorem corollary_4_7 (k : ℕ) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
        (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Z : ℕ × ℕ → Ω → Cube n), IsUniformSource P Z →
            1 - δ ≤ P.real {ω |
              (∃ y, I.loopOutput (1 / 2) δ (fun r i => Z (r, i) ω) = some y ∧
                I.H y = Hmin I.H) ∧
              (I.loopSteps (1 / 2) δ (fun r i => Z (r, i) ω) : ℝ)
                ≤ 2 ^ ((1 - I.c (1 / 2)) * n + f n) / δ ^ 2}) ∧
        1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) * (|Hmin I.H| / I.W) ^ 2
          ≤ I.c (1 / 2) ∧
        1 / (2 * Real.log 2) * (1 / (2 ^ (2 * k) * k ^ 2 * I.D)) * (|Hmin I.H| / I.W) ^ 2
          ≤ 1 / (2 * Real.log 2) * (1 / (I.LambdaMax ^ 2 * k ^ 2 * I.D)) *
              (|Hmin I.H| / I.W) ^ 2 := by sorry

end ShortPathDequant
