-- Prove2me | Theorems.hex_23.hex_1c.Thm_AutobidInapprox_poa_value_ratio_tight
-- name    : AutobidInapprox.poa_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:43:00.849782+00:00
-- url     : https://prove2.me/theorems/231cde5c-1799-5e91-a517-d746132e488e
-- title:
--   The value-ratio bound $2-1/\rho$ on the price of anarchy is tight
-- statement:
--   For all real numbers $1\le\rho\le M$, there is an instance with two autobidders, two items, nonnegative values, no reserve prices, and multiplier cap $M$, with the following properties:
--
--   1. on every item the values are within a factor $\rho$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$;
--   2. it has an autobidding equilibrium $(m,x)$ (Definition 2.1) with welfare $\mathrm{Wel}(x)=1$;
--   3. the optimal welfare is $\sup_{x^*}\mathrm{Wel}(x^*)=2-1/\rho$.
--
--   The instance has values $v_1=(1/\rho,\;1-1/\rho)$ and $v_2=(1,\;0)$ and multipliers $m=(\rho,1)$.
--
--   Every equilibrium on an instance with per-item value ratio $\rho$ satisfies $\rho\,\mathrm{OPT}\le(2\rho-1)\mathrm{Wel}$. This example shows that bound is attained, so the worst-case price of anarchy over such instances is exactly $2-1/\rho$ whenever the cap is at least $\rho$. For $\rho>M$ the cap bound $2-1/M$ is the smaller of the two.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), price of anarchy (2) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The value-ratio bound `2 − 1/ρ` on the price of anarchy is tight** (Definition 2.1 and the
price of anarchy (2), arXiv:2602.09110v1, pp. 8-9; cf. Proposition 2.6). For all `1 ≤ ρ ≤ M` there
is a plain instance with two autobidders, two items, nonnegative values and multiplier cap `M`, whose
values on every item are within a factor `ρ` of every positive value, having an autobidding
equilibrium of welfare `1` while the optimal welfare is `2 − 1/ρ`. -/
theorem poa_value_ratio_tight (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.welfare x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ := by
  sorry

end AutobidInapprox
