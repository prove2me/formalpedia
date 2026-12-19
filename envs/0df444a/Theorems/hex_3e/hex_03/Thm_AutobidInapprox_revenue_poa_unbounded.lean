-- Prove2me | Theorems.hex_3e.hex_03.Thm_AutobidInapprox_revenue_poa_unbounded
-- name    : AutobidInapprox.revenue_poa_unbounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:39:14.678552+00:00
-- url     : https://prove2.me/theorems/3e03111a-91dd-5e38-9fa7-38d9b46dce33
-- title:
--   Without reserve prices the revenue price of anarchy is unbounded
-- statement:
--   For every constant $K\in\mathbb R$ there is an instance with two autobidders and one item, nonnegative values, multiplier cap $M\ge1$, and no reserve prices or signals, such that
--
--   1. the instance has an autobidding equilibrium (Definition 2.1), and
--   2. every autobidding equilibrium $(m,x)$ satisfies
--   $$
--   K\cdot\mathrm{Rev}(m,x)<\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   So the revenue of equilibria cannot be guaranteed to be any constant fraction of the optimal welfare. This contrasts with welfare, where Proposition 2.6 guarantees at least half the optimum for every equilibrium. It also shows that the revenue price-of-anarchy bound $1/\gamma$ of Balseiro et al. (2021), recalled in Section 3.4, really needs the reserve prices set to $\gamma$-approximate signals.
--
--   The witness takes the cap $M=1$ and values $1$ and $\delta=1/(|K|+2)$ for the single item. Both multipliers are forced to $1$, autobidder $0$ wins the item, and it pays autobidder $1$'s bid $\delta$, while the optimal welfare is $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section 2 (pp. 7-9: revenue objective, Definition 2.1, Proposition 2.6); Section 3.4 (p. 17: revenue PoA 1/gamma of Balseiro et al. 2021 under gamma-approximate signals)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Without reserve prices the revenue price of anarchy is unbounded** (arXiv:2602.09110v1,
Section 2, pp. 7-9, revenue objective and Proposition 2.6; Section 3.4, p. 17, the revenue price of
anarchy `1/γ` of Balseiro et al. 2021 under `γ`-approximate signals). For every constant `K` there is
an instance with two autobidders, one item, nonnegative values, `M ≥ 1` and no reserve prices that
has an autobidding equilibrium, and in which every autobidding equilibrium satisfies
`K · Rev(m, x) < sup_{x*} Wel(x*)`. So without signals (`γ = 0`) no constant revenue guarantee holds,
whereas the welfare of every equilibrium is at least half the optimum (Proposition 2.6). -/
theorem revenue_poa_unbounded (K : ℝ) :
    ∃ I : Instance (Fin 2) (Fin 1), I.Valid ∧ I.NoReserve ∧ (∃ m x, I.IsEquilibrium m x) ∧
      ∀ m x, I.IsEquilibrium m x → K * I.revenue m x < I.optAllocWelfare := by
  sorry

end AutobidInapprox
