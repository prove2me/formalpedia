-- Prove2me | Theorems.hex_2d.hex_6a.Thm_AutobidInapprox_approx_poa_value_ratio
-- name    : AutobidInapprox.approx_poa_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:22:09.913884+00:00
-- url     : https://prove2.me/theorems/2d6a04be-19cc-5de5-a6ba-efd98e59cfab
-- title:
--   Approximate-equilibrium PoA under per-item value ratio $\rho$
-- statement:
--   Let $I$ be a valid instance with at least one autobidder, and let $0\le\beta\le1$. Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5), and let $y$ be any allocation. Then
--
--   $$
--   (1-\beta)\,\rho\,\mathrm{Wel}(y)\;\le\;\bigl((2-\beta)\rho-(1-\beta)\bigr)\,\mathrm{Wel}(x).
--   $$
--
--   For $\beta=0$ this is the bound $\mathrm{OPT}\le(2-1/\rho)\mathrm{Wel}(x)$ for exact equilibria. When all positive values on each item coincide ($\rho=1$), it gives $(1-\beta)\mathrm{Wel}(y)\le\mathrm{Wel}(x)$. This bound holds for every choice of multipliers, so on instances with bounded value heterogeneity, approximate equilibria cannot be much worse than $2-1/\rho$ times optimal.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Approximate equilibria on instances with bounded per-item value ratio** (Definition 2.5,
arXiv:2602.09110v1, p. 9, with the accounting of Proposition 2.6, p. 9 and Section A.1, p. 26). Let
`(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on a valid instance with at
least one autobidder, and suppose that on every item the values are within a factor `ρ ≥ 1` of every
positive value: `v_{i'j} ≤ ρ · v_{ij}` whenever `v_{ij} > 0`. Then every allocation `y` satisfies
`(1 − β) · ρ · Wel(y) ≤ ((2 − β) · ρ − (1 − β)) · Wel(x)`. -/
theorem approx_poa_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (1 - β) * ρ * I.welfare y ≤ ((2 - β) * ρ - (1 - β)) * I.welfare x := by
  sorry

end AutobidInapprox
