-- Prove2me | Theorems.hex_1e.hex_60.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_value_ratio
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:38:11.115048+00:00
-- url     : https://prove2.me/theorems/1e60d1e5-848b-59ef-942a-765157baaa80
-- title:
--   Approximate-equilibrium welfare loss versus revenue under per-item value ratio $\rho$
-- statement:
--   Let $I$ be a valid instance without reserve prices and with at least one autobidder. Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $0\le\beta\le1$, let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5), and let $y$ be any allocation. Then
--
--   $$
--   \rho\bigl(\mathrm{Wel}(y)-\mathrm{Wel}(x)\bigr)\;\le\;(\rho-1+\beta)\,\mathrm{Rev}(m,x).
--   $$
--
--   The welfare gap of an approximate equilibrium is thus controlled by its revenue, with a factor depending only on the value heterogeneity $\rho$ and the approximation level $\beta$. The factor vanishes when $\rho=1$ and $\beta=0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Approximate-equilibrium welfare loss versus revenue under bounded per-item value ratio**
(Definition 2.5, arXiv:2602.09110v1, p. 9, and the argument of Proposition 2.6, p. 9 and
Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a
valid instance without reserve prices and at least one autobidder, whose values on every item are
within a factor `ρ ≥ 1` of every positive value (`v_{i'j} ≤ ρ · v_{ij}` whenever `v_{ij} > 0`), and
let `y` be any allocation. Then `ρ · (Wel(y) − Wel(x)) ≤ (ρ − 1 + β) · Rev(m, x)`. -/
theorem approx_welfare_loss_le_revenue_value_ratio {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.welfare y - I.welfare x) ≤ (ρ - 1 + β) * I.revenue m x := by
  sorry

end AutobidInapprox
