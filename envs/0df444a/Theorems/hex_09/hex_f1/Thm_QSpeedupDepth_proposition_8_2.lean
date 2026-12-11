-- Prove2me | Theorems.hex_09.hex_f1.Thm_QSpeedupDepth_proposition_8_2
-- name    : QSpeedupDepth.proposition_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:20.564793+00:00
-- url     : https://prove2.me/theorems/09f1ee73-6246-52f4-856f-c4b53bca7c58
-- title:
--   Proposition 8.2 (p. 32): thresholds b − a = ε/2 with min{Pr[p ≤ a], Pr[p ≥ b]} ≥ min{ε/2, δ/2}
-- statement:
--   Let $p$ be a measurable random variable with values in $[0,1]$ on a probability space, $\mu=\mathbb E[p]$, $\varepsilon\in\mathbb R$ and $\delta=\Pr[|p-\mu|\ge\varepsilon]$. Then there are $a,b$ with $b-a=\varepsilon/2$ and $\min\{\Pr[p\le a],\Pr[p\ge b]\}\ge\min\{\varepsilon/2,\delta/2\}$.
--
--   Differences from the source:
--   - encoding: p supported on [0, 1] → p measurable with p(ω) ∈ [0, 1] for every ω; reason: changing p on a null set changes no probability
-- source:
--   arXiv:2608.19158v1, Proposition 8.2, p. 32

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace QSpeedupDepth

/-- **Proposition 8.2** (arXiv:2608.19158v1, p. 32). If `p` is a random variable supported on `[0, 1]`,
`µ = E[p]` and `δ = Pr[|p − µ| ≥ ε]`, there are thresholds `b − a = ε/2` with
`min{Pr[p ≤ a], Pr[p ≥ b]} ≥ min{ε/2, δ/2}`. -/
theorem proposition_8_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hp : Measurable p) (hp01 : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) (ε : ℝ) :
    ∃ a b : ℝ, b - a = ε / 2 ∧
      min (ε / 2) (μ.real {ω | ε ≤ |p ω - ∫ ω', p ω' ∂μ|} / 2) ≤
        min (μ.real {ω | p ω ≤ a}) (μ.real {ω | b ≤ p ω}) := by sorry

end QSpeedupDepth
