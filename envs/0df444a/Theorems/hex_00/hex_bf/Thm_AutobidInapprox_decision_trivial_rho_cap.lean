-- Prove2me | Theorems.hex_00.hex_bf.Thm_AutobidInapprox_decision_trivial_rho_cap
-- name    : AutobidInapprox.decision_trivial_rho_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:39:06.328347+00:00
-- url     : https://prove2.me/theorems/00bfbb55-b847-56da-8c12-e820aee6930f
-- title:
--   The welfare decision problem is trivial for $\rho\ge 2-1/M$
-- statement:
--   Section 2 (p. 10) considers the decision problem of whether there exists an autobidding equilibrium whose welfare is within a factor $\rho\ge1$ of the optimal $\sup_{x^*}\mathrm{LWel}(x^*)$. It observes that, in view of Proposition 2.4, the question is trivial when $\rho\ge2$. This theorem lowers the triviality threshold from $2$ to $2-1/M$, where $M$ is the multiplier cap.
--
--   Let $I$ be a plain instance (no reserve prices) with at least one autobidder, nonnegative values, and multiplier cap $M\ge1$. Suppose
--
--   $$
--   \rho\;\ge\;2-\frac1M .
--   $$
--
--   Then:
--
--   1. an autobidding equilibrium of $I$ exists (Proposition 2.4); and
--   2. every autobidding equilibrium $(m,x)$ of $I$ satisfies
--   $$
--   \sup_{x^*}\mathrm{LWel}(x^*)\le\rho\cdot\mathrm{LWel}(x).
--   $$
--
--   So for $\rho\ge2-1/M$ the decision question always has the answer *yes*. The threshold $2-1/M$ is the exact worst-case price of anarchy for cap $M$, which is attained on some instance. As $M\to\infty$ the threshold tends to $2$, the constant in Corollary 3.15.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), decision-version remark on p. 10, Proposition 2.4 (p. 8) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The decision version is trivial for `ρ ≥ 2 − 1/M`** (cap-dependent form of the remark on
arXiv:2602.09110v1, p. 10: "whether there exists an autobidding equilibrium whose welfare is within
a certain factor `ρ ≥ 1` from the optimal `sup LWel(x*)`. In view of Proposition 2.4, this question
is trivial when `ρ ≥ 2`"). On a valid plain instance with at least one autobidder and multiplier cap
`M`, if `ρ ≥ 2 − 1/M` then an autobidding equilibrium `(m, x)` with
`sup_{x*} LWel(x*) ≤ ρ · LWel(x)` exists, and in fact every equilibrium satisfies this bound. -/
theorem decision_trivial_rho_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ρ : ℝ) (hρ : 2 - 1 / I.M ≤ ρ) :
    (∃ m x, I.IsEquilibrium m x) ∧
      ∀ m x, I.IsEquilibrium m x → I.optAllocWelfare ≤ ρ * I.welfare x := by
  sorry

end AutobidInapprox
