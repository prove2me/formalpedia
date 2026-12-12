-- Prove2me | Theorems.hex_26.hex_2d.Thm_MayersUSQC_proposition_5
-- name    : MayersUSQC.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:40.441344+00:00
-- url     : https://prove2.me/theorems/262d4258-22c7-5a95-83fd-f587b9cb2f18
-- title:
--   Proposition 5 — $\Pr(a_y\ge q\mu p(y))\le1/q$ when $\sum_ya_y\le\mu$
-- statement:
--   Let $\mu>0$, let $p$ be any probability distribution on a set $Y$, let $a_y>0$ ($y\in Y$) with $\sum_{y\in Y}a_y\le\mu$, and let $q>0$. Then $\Pr_{y\sim p}(a_y\ge q\mu p(y))\le1/q$.
--
--   Differences from the source:
--   - encoding: a distribution p on Y and Σ_y a_y ≤ μ → a PMF p on Y; a summable with tsum ≤ μ; the probability as p.toOuterMeasure in [0, ∞] compared with ENNReal.ofReal (1/q); reason: a sum of positive reals bounded by μ is summable; the same quantities
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 5, p. 387

import Mathlib

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 5 (p. 387): consider any `μ > 0` and
any distribution of probability `p` on a set `Y`. Let `a_y`, `y ∈ Y`, be positive real numbers
with `Σ_{y ∈ Y} a_y ≤ μ`, and let `q > 0`. Then `Pr(a_y ≥ q μ p(y)) ≤ 1/q`. -/
theorem proposition_5 {Y : Type*} (p : PMF Y) (a : Y → ℝ) (μ q : ℝ) (hμ : 0 < μ)
    (ha : ∀ y, 0 < a y) (hsum : Summable a) (hle : ∑' y, a y ≤ μ) (hq : 0 < q) :
    p.toOuterMeasure {y | q * μ * (p y).toReal ≤ a y} ≤ ENNReal.ofReal (1 / q) := by sorry

end MayersUSQC
