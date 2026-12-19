-- Prove2me | Theorems.hex_41.hex_dc.Thm_AutobidInapprox_responsive_mono
-- name    : AutobidInapprox.responsive_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:21:57.371869+00:00
-- url     : https://prove2.me/theorems/41dc2987-a6f0-57a0-aaa5-4a7bea08ea18
-- title:
--   Responsive learning sequences are monotone in $\alpha$ and $\beta$
-- statement:
--   Let $I$ be an instance of parallel second-price auctions and let $(m^{(t)},x^{(t)})_{t=1}^{T}$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7). That is:
--
--   1. it satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1);
--   2. $m^{(t)}_i\ge m_{\mathrm{safe},i}$ for all $i$ and $t$;
--   3. for some $c>0$, every $s>0$, every autobidder $i$ and all rounds $t_1<t_2$ with $t_2-t_1>\alpha T$ during which $i$'s cumulative value-to-payment ratio stays at least $1+s$, the average multiplier of $i$ over $(t_1,t_2]$ is at least $\min\{M,(1+cs)m_{\mathrm{safe},i}\}$.
--
--   If $\alpha'\ge\alpha$ and $\beta'\ge\beta$, then the same sequence is an $(\alpha',\beta',\mu)$-approximate responsive learning sequence. A larger slack $\beta'$ weakens Item 1. A larger $\alpha'$ only shrinks the family of windows $t_2-t_1>\alpha' T$ on which Item 3 is required, and the same constant $c$ still works.
--
--   So the classes of approximate responsive learning sequences grow as $\alpha$ and $\beta$ grow. Hardness of computing such sequences with good welfare (Theorem 4.9) is therefore strongest for small $\alpha,\beta$, while existence results are strongest for large $\alpha,\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 (p. 21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Responsive learning sequences are monotone in `α` and `β`** (Definition 4.7,
arXiv:2602.09110v1, p. 21). An `(α, β, μ)`-approximate responsive learning sequence is an
`(α', β', μ)`-approximate responsive learning sequence for all `α' ≥ α` and `β' ≥ β`: a larger slack
weakens the time-average RoS constraints, and a larger `α` restricts the responsiveness requirement to
fewer (longer) windows. -/
theorem responsive_mono {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (α α' β β' μ : ℝ) (hα : α ≤ α') (hβ : β ≤ β') (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsResponsive T α β μ m x) : I.IsResponsive T α' β' μ m x := by
  sorry

end AutobidInapprox
