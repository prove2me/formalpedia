-- Prove2me | Theorems.hex_21.hex_90.Thm_AutobidInapprox_approx_poa_multiplier_spread
-- name    : AutobidInapprox.approx_poa_multiplier_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:24:26.409234+00:00
-- url     : https://prove2.me/theorems/21908f9e-862b-5066-9371-f92429698e86
-- title:
--   Approximate-equilibrium PoA bound under multiplier spread $\kappa$
-- statement:
--   Let $I$ be a valid instance with at least one autobidder, and let $0\le\beta\le1$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) whose multipliers have spread at most $\kappa$, meaning $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Let $y$ be any feasible allocation. Then
--
--   $$
--   (1-\beta)\,\kappa\,\mathrm{Wel}(y)\;\le\;\bigl((2-\beta)\kappa-(1-\beta)\bigr)\,\mathrm{Wel}(x).
--   $$
--
--   Multipliers lie in $[1,M]$, so the spread is always at most the cap $M$. Taking $\kappa=M$ recovers the cap-dependent bound $(1-\beta)M\,\mathrm{Wel}(y)\le((2-\beta)M-(1-\beta))\,\mathrm{Wel}(x)$. At the other extreme, equal multipliers ($\kappa=1$) give $(1-\beta)\,\mathrm{Wel}(y)\le\mathrm{Wel}(x)$. For exact equilibria ($\beta=0$), the bound reads $\mathrm{OPT}\le(2-1/\kappa)\,\mathrm{Wel}(x)$. The approximation-ratio gap of Theorem 4.5 can therefore only be realized by approximate equilibria whose multipliers are widely spread.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Price of anarchy of approximate equilibria under multiplier spread** (Definition 2.5 and the
argument of Proposition 2.6, arXiv:2602.09110v1, pp. 8-9 and Section A.1, p. 26). Let `(m, x)` be a
`β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a valid instance with at least one
autobidder, whose multipliers have spread at most `κ` (`m i ≤ κ · m i'` for all `i, i'`), and let
`y` be any allocation. Then `(1 − β) · κ · Wel(y) ≤ ((2 − β) · κ − (1 − β)) · Wel(x)`. Since
multipliers lie in `[1, M]`, `κ = M` always works and recovers `approx_poa_two_minus_inv_cap`. -/
theorem approx_poa_multiplier_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (κ : ℝ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    (1 - β) * κ * I.welfare y ≤ ((2 - β) * κ - (1 - β)) * I.welfare x := by
  sorry

end AutobidInapprox
