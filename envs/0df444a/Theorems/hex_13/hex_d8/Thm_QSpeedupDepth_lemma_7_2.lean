-- Prove2me | Theorems.hex_13.hex_d8.Thm_QSpeedupDepth_lemma_7_2
-- name    : QSpeedupDepth.lemma_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:09.726888+00:00
-- url     : https://prove2.me/theorems/13d884b9-93c5-5287-b0c5-de4d8f54081d
-- title:
--   Lemma 7.2 (p. 24): large distance implies hitting, Pr[A]·Pr[dist_{D_x}(x,A) ≥ τ ∧ (m,γ)-spread] ≤ exp(−Ω((τ−γ)²m/(γt)))
-- statement:
--   There is an absolute $c>0$ such that for all $N,t$, every $A\subseteq\{0,1\}^N$, every family of probability distributions $D_x$ on subsets of $[N]$ of size $\le t$, every $m\in[N]$ and $0<\gamma<\tau$:
--   $$\Pr[A]\cdot\Pr_x\big[\mathrm{dist}_{D_x}(x,A)\ge\tau\ \text{and}\ D_x\text{ is }(m,\gamma)\text{-spread}\big]\le\exp\Big(-\frac{c(\tau-\gamma)^2m}{\gamma t}\Big).$$
--
--   Differences from the source:
--   - reading: Ω(·) in the exponent → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: distributions D_x; dist_{D}(x, A) = min_{y∈A} → weight functions D x : Finset (Fin N) → ℝ with IsSetDist and SupportedLE; distDSet = infimum over A (0 for A = ∅); reason: for A = ∅ the factor Pr[A] = 0 makes both sides agree
-- source:
--   arXiv:2608.19158v1, Lemma 7.2, p. 24

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 7.2** (large distance implies hitting; arXiv:2608.19158v1, p. 24). For `A ⊆ {0,1}^N`,
distributions `D_x` on subsets of size `≤ t`, `m ∈ [N]` and `0 < γ < τ`,
`Pr[A] · Pr[dist_{D_x}(x, A) ≥ τ and D_x is (m, γ)-spread] ≤ exp(−c (τ − γ)² m/(γ t))`. -/
theorem lemma_7_2 : ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
    (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∀ γ τ : ℝ, 0 < γ → γ < τ →
      prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
        Real.exp (-(c * (τ - γ) ^ 2 * m / (γ * t))) := by sorry

end QSpeedupDepth
