-- Prove2me | Theorems.hex_15.hex_9d.Thm_QSpeedupDepth_corollary_6_4
-- name    : QSpeedupDepth.corollary_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:44.311791+00:00
-- url     : https://prove2.me/theorems/159d321c-be1b-52db-b411-1454e5d00699
-- title:
--   Corollary 6.4 (p. 19): Talagrand corollary, Pr[A]·Pr[‖W(x)‖_∞ ≤ γ ∧ dist_{W(x)}(x,A) ≥ ε] ≤ exp(−Ω(ε²/(γt)))
-- statement:
--   There is an absolute $c>0$ such that for every $N$, $A\subseteq\{0,1\}^N$, nonnegative vectors $W(x)\in\mathbb R^N_{\ge0}$ with $\|W(x)\|_1\le t$, and $\gamma,\varepsilon>0$:
--   $$\Pr[A]\cdot\Pr_x\big[\|W(x)\|_\infty\le\gamma\ \text{and}\ \mathrm{dist}_{W(x)}(x,A)\ge\varepsilon\big]\le\exp\big(-c\,\varepsilon^2/(\gamma t)\big).$$
--
--   Differences from the source:
--   - reading: Ω(·) in the exponent → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: dist_{W}(x, A) = min_{y∈A} → infimum over A (0 for A = ∅); t a natural number; reason: for A = ∅ the factor Pr[A] = 0 makes both sides agree; t is the number of parallel queries throughout the paper
-- source:
--   arXiv:2608.19158v1, Corollary 6.4, p. 19

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Corollary 6.4** (arXiv:2608.19158v1, p. 19). For `A ⊆ {0,1}^N` and vectors `W(x) ∈ ℝ^N_{≥0}` with
`‖W(x)‖_1 ≤ t`, for all `γ, ε > 0`:
`Pr[A] · Pr[‖W(x)‖_∞ ≤ γ and dist_{W(x)}(x, A) ≥ ε] ≤ exp(−c ε²/(γ t))` (`c` absolute). -/
theorem corollary_6_4 : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (A : Set (Cube N)) (W : Cube N → Fin N → ℝ),
    (∀ x i, 0 ≤ W x i) → ∀ t : ℕ, (∀ x, ∑ i, W x i ≤ t) → ∀ γ ε : ℝ, 0 < γ → 0 < ε →
      prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
        Real.exp (-(c * ε ^ 2 / (γ * t))) := by sorry

end QSpeedupDepth
