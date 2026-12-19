-- Prove2me | Theorems.hex_02.hex_d6.Thm_AutobidInapprox_signal_gap_needs_cap
-- name    : AutobidInapprox.signal_gap_needs_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:13:33.139914+00:00
-- url     : https://prove2.me/theorems/02d6208b-3374-5837-b854-15a79429cbea
-- title:
--   Under $\gamma$-signal reserves, a gap $2/(1+\gamma)$ needs $\gamma M\ge1$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and multiplier cap $M$, whose reserve prices are $\gamma$-approximate signals with $0\le\gamma<1$ (Definition 3.16). Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated and $\mathrm{LWel}(x)>0$. If
--
--   $$
--   \mathrm{LWel}(x)\;\le\;\frac{1+\gamma}{2}\cdot\sup_{x^*}\mathrm{LWel}(x^*),
--   $$
--
--   then
--
--   $$
--   \gamma\cdot M\;\ge\;1 .
--   $$
--
--   Theorem 3.19 shows that under $\gamma$-signal reserves it is NP-hard to approximate the optimal equilibrium within $2/(1+\gamma+\epsilon)$. A reduction establishing this gap must produce equilibria whose liquid welfare is about a $(1+\gamma)/2$ fraction of the optimum. This theorem shows that such equilibria can exist only when the multiplier cap is at least $1/\gamma$. For a fixed cap $M<1/\gamma$, the price of anarchy under $\gamma$-signal reserves is $(2M-1-\gamma M)/(M-\gamma)$, which is strictly below $2/(1+\gamma)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 3.16 (p. 17), Theorem 3.19 and the PoA discussion of Section 3.4 (pp. 17-18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Under γ-signal reserves, a welfare gap `2/(1 + γ)` needs `γ · M ≥ 1`** (Definition 3.16 and the
threshold `2/(1 + γ + ε)` of Theorem 3.19, arXiv:2602.09110v1, pp. 17-18). At an autobidding
equilibrium with γ-approximate signals as reserve prices (`0 ≤ γ < 1`), nonnegative values, every
item fully allocated and positive liquid welfare, if `2 · LWel(x) ≤ (1 + γ) · sup LWel(x*)`, then
the multiplier cap satisfies `γ · M ≥ 1`. -/
theorem signal_gap_needs_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (hW : 0 < I.welfare x)
    (hgap : 2 * I.welfare x ≤ (1 + γ) * I.optAllocWelfare) :
    1 ≤ γ * I.M := by
  sorry

end AutobidInapprox
