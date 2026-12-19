-- Prove2me | Theorems.hex_1b.hex_6a.Thm_AutobidInapprox_signal_poa_spread
-- name    : AutobidInapprox.signal_poa_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:26:31.385569+00:00
-- url     : https://prove2.me/theorems/1b6a564c-f2d7-57b2-8bcc-17679f57d0aa
-- title:
--   PoA under $\gamma$-signal reserves and multiplier spread $\kappa$
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values, whose reserve prices are $\gamma$-approximate signals with $0\le\gamma\le1$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated. Suppose its multipliers have spread at most $\kappa$, meaning $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Then
--
--   $$
--   (\kappa-\gamma)\,\sup_{x^*}\mathrm{LWel}(x^*)\;\le\;(2\kappa-1-\gamma\kappa)\,\mathrm{LWel}(x).
--   $$
--
--   Multipliers lie in $[1,M]$, so the spread is always at most $M$; taking $\kappa=M$ recovers the cap-dependent signal bound $(M-\gamma)\mathrm{OPT}\le(2M-1-\gamma M)\mathrm{LWel}(x)$. For $\kappa=1$, that is, equal multipliers, the equilibrium is welfare-optimal. When $\gamma<1$ the ratio $(2\kappa-1-\gamma\kappa)/(\kappa-\gamma)$ increases with $\kappa$, so bad equilibria under signals must have widely spread multipliers.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 3.16 (p. 17) and the 2 − γ bound recalled in Section 3.4 (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Price of anarchy under γ-signal reserves and multiplier spread `κ`** (Definition 3.16 and the
`2 − γ` bound recalled in arXiv:2602.09110v1, Section 3.4, p. 18, with the multipliers of
Definition 2.1, p. 8). At an autobidding equilibrium with γ-approximate signals as reserve prices
(`0 ≤ γ ≤ 1`), nonnegative values, every item fully allocated, and multipliers of spread at most
`κ` (`m i ≤ κ · m i'` for all `i, i'`), `(κ − γ) · sup LWel(x*) ≤ (2κ − 1 − γκ) · LWel(x)`.
Taking `κ = M` recovers `signal_poa_cap`; with equal multipliers (`κ = 1`) the equilibrium is
optimal. -/
theorem signal_poa_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (κ - γ) * I.optAllocWelfare ≤ (2 * κ - 1 - γ * κ) * I.welfare x := by
  sorry

end AutobidInapprox
