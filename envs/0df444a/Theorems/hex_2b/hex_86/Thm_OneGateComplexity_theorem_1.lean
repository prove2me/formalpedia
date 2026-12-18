-- Prove2me | Theorems.hex_2b.hex_86.Thm_OneGateComplexity_theorem_1
-- name    : OneGateComplexity.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:28.722364+00:00
-- url     : https://prove2.me/theorems/2b86426a-de4c-5a18-9ec2-57b1bbc96d84
-- title:
--   Theorem 1 — random Pauli rotations: $\sup_V\mathbb P[d_2(U(\theta),V)\le1]\le e^{-\Omega(T)}$ for $1\le T\le2^{n-4}$
-- statement:
--   There is an absolute constant $c>0$ such that for all $n$, all $1\le T\le2^{n-4}$ and every $V\in U(N)$, the random Pauli rotation product $U(\theta)=e^{i\theta_TP_T}\cdots e^{i\theta_1P_1}$ ($P_j$ uniform on $\mathfrak p^\circ_n$, $\theta_j$ uniform on $\mathbb T$, all independent) satisfies
--   $$\mathbb P[d_2(U(\theta),V)\le1]\le\exp(-cT),$$
--   i.e. $\sup_{V\in U(N)}\mathbb P[d_2(U(\theta),V)\le1]\le\exp(-\Omega(T))$.
--
--   Differences from the source:
--   - reading: exp(−Ω(T)) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - encoding: 1 ≤ T ≤ 2^{n−4} → 4 ≤ n, 1 ≤ T, T ≤ 2^(n − 4) in ℕ; reason: for n < 4 the source range is empty; 4 ≤ n restores this under truncated subtraction; same instances
--   - encoding: sup_V P[…] ≤ X → ∀ V, P[…] ≤ X; reason: a supremum is bounded by X iff every term is
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_4c.hex_4c.Def_OneGateComplexity_PauliRotations

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Theorem 1 (arXiv:2609.17457v1, p. 6). Random Pauli rotations: there is an absolute `c > 0`
such that for all `n` and `1 ≤ T ≤ 2^{n−4}`, `sup_{V ∈ U(N)} P[d₂(U(θ), V) ≤ 1] ≤ exp(−cT)`. -/
theorem theorem_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ n T : ℕ, 4 ≤ n → 1 ≤ T → T ≤ 2 ^ (n - 4) → ∀ V : UN n,
      (rotLaw n T).real {ω | d2 (rotU ω) (V : Mat n) ≤ 1} ≤ Real.exp (-(c * T)) := by sorry

end OneGateComplexity
