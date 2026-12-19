-- Prove2me | Theorems.hex_2d.hex_f0.Thm_AutobidInapprox_signal_revenue_sandwich
-- name    : AutobidInapprox.signal_revenue_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:55:13.426514+00:00
-- url     : https://prove2.me/theorems/2df0b9a9-5a2e-550a-9a3a-f10bda280319
-- title:
--   Under $\gamma$-approximate signals, $\gamma\,\mathrm{LWel}\le\mathrm{Revenue}\le\mathrm{LWel}$ at equilibrium
-- statement:
--   Section 3.4 (p. 17) uses $\gamma$-approximate signals as reserve prices (Definition 3.16): for every autobidder $i$ and item $j$, $\mathrm{sig}_{ij}\in[\gamma v_{ij},v_{ij}]$, and $\mathrm{sig}_{ij}$ is a reserve price that $i$ faces on $j$. The paper's revenue analysis rests on the observation that "each edge autobidder has to pay at least ... the reserve price". Its revenue bound is compared with the revenue price-of-anarchy bound $1/\gamma$ of Balseiro et al. (2021).
--
--   This lemma records the general form of that observation. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium of an instance with $\gamma$-approximate signals, possibly with item reserve prices as well. Write $p_{ij}$ for the price autobidder $i$ pays per unit of item $j$: the maximum of the highest competing bid and the reserve $i$ faces. Then
--
--   $$\gamma\cdot\mathrm{LWel}(\boldsymbol x)\ \le\ \sum_{i,j}x_{ij}\,p_{ij}\ \le\ \mathrm{LWel}(\boldsymbol x).$$
--
--   The lower bound holds because every winner pays at least its signal reserve, $p_{ij}\ge\mathrm{sig}_{ij}\ge\gamma v_{ij}$. The upper bound is the RoS constraint summed over all autobidders. Consequently, every equilibrium's revenue is within a factor $1/\gamma$ of every other equilibrium's welfare, and hence of its revenue. That is the PoA bound which Theorem 3.17's threshold $1/(\gamma+\epsilon)$ approaches.
--
--   **Formalization Note** The revenue is the total payment $\sum_{i,j}x_{ij}p_{ij}$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.4, p. 17: Definition 3.16 and the discussion before Theorem 3.17 ('each edge autobidder has to pay at least (1+eps)gamma, which is the reserve price') and after it (revenue PoA bound 1/gamma of Balseiro et al. 2021)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Revenue under γ-approximate signals** (arXiv:2602.09110v1, Section 3.4, p. 17). When signals
are used as reserve prices, every winner pays at least its reserve, so at an autobidding
equilibrium `γ · LWel(x) ≤ Revenue ≤ LWel(x)`; this is the revenue PoA bound `1/γ` the paper
compares Theorem 3.17 with. -/
theorem signal_revenue_sandwich {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (γ : ℝ) (hsig : I.GammaSignals γ)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    γ * I.welfare x ≤ I.revenue m x ∧ I.revenue m x ≤ I.welfare x := by
  sorry
end AutobidInapprox
