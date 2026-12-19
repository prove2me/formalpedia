-- Prove2me | Theorems.hex_0f.hex_27.Thm_AutobidInapprox_approx_gap_needs_spread
-- name    : AutobidInapprox.approx_gap_needs_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:01:26.270425+00:00
-- url     : https://prove2.me/theorems/0f27654f-3d94-57f3-bef9-ec5b20b63c4c
-- title:
--   Approximate equilibria with gap $2-\varepsilon$ need widely spread multipliers
-- statement:
--   Let $I$ be a valid instance with at least one autobidder, and let $0\le\beta\le1$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with positive welfare. Suppose $y$ is an allocation with
--
--   $$
--   (2-\varepsilon)\,\mathrm{Wel}(x)\;\le\;\mathrm{Wel}(y).
--   $$
--
--   Then there are autobidders $i,i'$ with
--
--   $$
--   (1-\beta)\,m_{i'}\;\le\;(\varepsilon+\beta-\beta\varepsilon)\,m_i .
--   $$
--
--   For exact equilibria ($\beta=0$) this reads $m_{i'}\le\varepsilon m_i$. For small $\beta$ the ratio of the largest to the smallest multiplier is still at least roughly $1/(\varepsilon+\beta)$. So approximate equilibria that are only a $(2-\varepsilon)$-approximation of the optimum must have widely spread multipliers. This is the regime used by the hardness results for approximate equilibria and learning sequences in Section 4.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **For approximate equilibria, a welfare gap `2 − ε` needs widely spread multipliers**
(Definition 2.5, arXiv:2602.09110v1, p. 9, with the accounting of Proposition 2.6, p. 9 and
Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a
valid instance with at least one autobidder, with positive welfare, and let `y` be an allocation with
`(2 − ε) · Wel(x) ≤ Wel(y)`. Then there are autobidders `i, i'` with
`(1 − β) · m_{i'} ≤ (ε + β − β ε) · m_i`. For `β = 0` this says `m_{i'} ≤ ε · m_i`. -/
theorem approx_gap_needs_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (ε : ℝ)
    (hW : 0 < I.welfare x) (hgap : (2 - ε) * I.welfare x ≤ I.welfare y) :
    ∃ i i', (1 - β) * m i' ≤ (ε + β - β * ε) * m i := by
  sorry

end AutobidInapprox
