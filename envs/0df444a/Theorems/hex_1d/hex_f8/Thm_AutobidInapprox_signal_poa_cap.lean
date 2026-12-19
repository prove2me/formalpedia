-- Prove2me | Theorems.hex_1d.hex_f8.Thm_AutobidInapprox_signal_poa_cap
-- name    : AutobidInapprox.signal_poa_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:30:12.037304+00:00
-- url     : https://prove2.me/theorems/1df8708e-7b5d-54a1-833f-229b62940d2d
-- title:
--   PoA under $\gamma$-signal reserves and cap $M$: at most $\frac{2M-1-\gamma M}{M-\gamma}$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values $v_{ij}\ge0$, and multiplier cap $M$. Suppose the reserve prices are $\gamma$-approximate signals with $0\le\gamma\le1$ (Definition 3.16), that is, $\mathrm{sig}_{ij}\in[\gamma v_{ij},v_{ij}]$ and autobidder $i$ faces reserve $\mathrm{sig}_{ij}$ on item $j$. Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated. Then
--
--   $$
--   (M-\gamma)\cdot\sup_{x^*}\mathrm{LWel}(x^*)\;\le\;(2M-1-\gamma M)\cdot\mathrm{LWel}(x).
--   $$
--
--   Equivalently, when $M>\gamma$ the price of anarchy is at most
--
--   $$
--   \frac{2M-1-\gamma M}{M-\gamma}.
--   $$
--
--   This bound is at most each of the two known bounds. Compared with the bound $2-\gamma$ of Balseiro et al. [2021] recalled in Section 3.4, the difference is
--
--   $$
--   (2-\gamma)(M-\gamma)-(2M-1-\gamma M)=(1-\gamma)^2\ge0 .
--   $$
--
--   Compared with the cap bound $2-1/M$, the difference is
--
--   $$
--   \Bigl(2-\frac1M\Bigr)(M-\gamma)-(2M-1-\gamma M)=\frac{\gamma(M-1)^2}{M}\ge0 .
--   $$
--
--   For $\gamma=0$ the bound reduces to $2-1/M$, for $M=1$ it gives price of anarchy $1$, and it tends to $2-\gamma$ as $M\to\infty$.
--
--   **Formalization Note** As in the formal version of the $2-\gamma$ bound, full allocation of every item is assumed explicitly. With signal reserves, an item may stay partly unsold at equilibrium.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 3.16 and the 2−γ PoA bound of Balseiro et al. [2021] recalled in Section 3.4 (pp. 17-18); multiplier cap of Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Price of anarchy under γ-signal reserves and multiplier cap `M`** (Definition 3.16 and the
`2 − γ` bound recalled in arXiv:2602.09110v1, Section 3.4, p. 18, combined with the cap `M` of
Definition 2.1, p. 8). At an autobidding equilibrium with γ-approximate signals as reserve prices
(`0 ≤ γ ≤ 1`), nonnegative values and every item fully allocated,
`(M − γ) · sup LWel(x*) ≤ (2M − 1 − γM) · LWel(x)`. For `γ = 0` this is the bound `2 − 1/M`, and as
`M → ∞` it tends to `2 − γ`. -/
theorem signal_poa_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    (I.M - γ) * I.optAllocWelfare ≤ (2 * I.M - 1 - γ * I.M) * I.welfare x := by
  sorry

end AutobidInapprox
