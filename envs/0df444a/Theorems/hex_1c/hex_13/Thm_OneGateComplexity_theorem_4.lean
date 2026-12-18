-- Prove2me | Theorems.hex_1c.hex_13.Thm_OneGateComplexity_theorem_4
-- name    : OneGateComplexity.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:21.445371+00:00
-- url     : https://prove2.me/theorems/1c13bad8-240d-55b1-b26a-de7072ee3f4b
-- title:
--   Theorem 4 — Kac's walk: $\sup_{V\in SO(N)}\mathbb P[\|U_T-V\|_{\mathrm{op}}\le1/2]\le e^{-\Omega(T)}$ for $2\le T\le c_0N$
-- statement:
--   For Kac's random walk on $SO(N)$, $N=2^n$, there exist absolute constants $c_0,a>0$ such that for all $n$, all $2\le T\le c_0N$ and every $V\in SO(N)$,
--   $$\mathbb P\Big[\|U_T-V\|_{\mathrm{op}}\le\frac12\Big]\le\exp(-aT).$$
--
--   Differences from the source:
--   - reading: exp(−Ω(T)) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - encoding: sup_V P[…] ≤ X → ∀ V, P[…] ≤ X; reason: a supremum is bounded by X iff every term is
--   - encoding: a uniformly random pair of coordinates i, j and θ uniform on [0, 2π) → an ordered pair of distinct coordinates, uniform, and θ uniform on ℝ/2πℤ; reason: reversing the pair turns θ into −θ, which preserves the uniform law; the uniform law on ℝ/2πℤ is that of [0, 2π); same law of U_T
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
--   - encoding: n ≥ 1 implicit (N = 2^n ≥ 2, so a pair of distinct coordinates exists) → every n : ℕ; reason: for n = 0 (N = 1) there is no pair of distinct coordinates, the step law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Theorem 4, p. 21

import Mathlib
import Definitions.hex_3e.hex_6a.Def_OneGateComplexity_Kac

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Theorem 4 (arXiv:2609.17457v1, p. 21). Kac's random walk on `SO(N)`, `N = 2^n`: there exist
absolute constants `c₀, a > 0` such that for all `n` and `2 ≤ T ≤ c₀N`,
`sup_{V ∈ SO(N)} P[‖U_T − V‖_op ≤ 1/2] ≤ exp(−aT)`. -/
theorem theorem_4 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → (T : ℝ) ≤ c₀ * 2 ^ n →
      ∀ V : SON n,
        (kacLaw n T).real {ω | opNorm (kacU ω - (V : Matrix (Idx n) (Idx n) ℝ)) ≤ 1 / 2} ≤
          Real.exp (-(a * T)) := by sorry

end OneGateComplexity
