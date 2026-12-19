-- Prove2me | Theorems.hex_06.hex_4a.Thm_AutobidInapprox_approx_equilibrium_poa_strict
-- name    : AutobidInapprox.approx_equilibrium_poa_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:45:40.418089+00:00
-- url     : https://prove2.me/theorems/064ac89c-aa91-5fba-baeb-4fa0e574bb50
-- title:
--   Strict approximate price of anarchy: $(1-\beta)\mathrm{Wel}(y)<(2-\beta)\mathrm{Wel}(x)$
-- statement:
--   Let $I$ be a valid instance (nonnegative values, $M\ge1$) with at least one autobidder. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium of $I$ (Definition 2.5) with $\beta<1$, and let $y$ be any allocation, with every item fully allocated, whose welfare is positive. Then
--
--   $$
--   (1-\beta)\,\mathrm{Wel}(y)<(2-\beta)\,\mathrm{Wel}(x).
--   $$
--
--   The argument of Proposition 2.6 (Section A.1), applied to Definition 2.5, gives the weak inequality $(1-\beta)\mathrm{Wel}(y)\le(2-\beta)\mathrm{Wel}(x)$. This theorem shows that it is never an equality. Since the ratio $(2-\beta)/(1-\beta)$ is approached by explicit instances, the approximate price-of-anarchy bound is a supremum that no single instance attains. For $\beta=0$ this recovers the strict form $\mathrm{OPT}<2\,\mathrm{Wel}(x)$ of Proposition 2.6.
--
--   The proof refines the classical accounting. Fix for each item a bidder $i^*_j$ of highest value, and let $B$ be the welfare collected in $x$ by winners other than $i^*_j$. Then $(1-\beta)\mathrm{Wel}(y)\le(2-\beta)\mathrm{Wel}(x)-(1-\beta)B$. If $B=0$, every such winner has value $0$, so its bid is $0$. By the near-top condition every bid on its item is then $0$, so the competing prices vanish and $\mathrm{Wel}(y)\le\mathrm{Wel}(x)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26), applied to Definition 2.5 (p. 9)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate price-of-anarchy bound is never attained** (strict form of the bound
`(1 − β) Wel(y) ≤ (2 − β) Wel(x)` obtained from the argument of Proposition 2.6 under Definition 2.5,
arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`β < 1` on a valid instance with at least one autobidder, and let `y` be any allocation of positive
welfare. Then `(1 − β) · Wel(y) < (2 − β) · Wel(x)`. -/
theorem approx_equilibrium_poa_strict {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ1 : β < 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (hpos : 0 < I.welfare y) :
    (1 - β) * I.welfare y < (2 - β) * I.welfare x := by
  sorry

end AutobidInapprox
