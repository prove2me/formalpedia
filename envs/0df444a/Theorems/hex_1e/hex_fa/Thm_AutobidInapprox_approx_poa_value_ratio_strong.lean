-- Prove2me | Theorems.hex_1e.hex_fa.Thm_AutobidInapprox_approx_poa_value_ratio_strong
-- name    : AutobidInapprox.approx_poa_value_ratio_strong
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:26:26.77807+00:00
-- url     : https://prove2.me/theorems/1efac41e-cbcc-56d1-a71c-a3360332094d
-- title:
--   Sharper approximate value-ratio PoA: $(1-\beta)\rho\,\mathrm{OPT}\le((2-\beta)\rho-1)\mathrm{Wel}$
-- statement:
--   This is a sharper price-of-anarchy bound for approximate autobidding equilibria on instances with a bounded value ratio.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $0\le\beta<1$ on an instance with nonnegative values. Suppose the positive values on each item are within a factor $\rho\ge1$ of each other: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Then
--
--   $$
--   (1-\beta)\,\rho\,\mathrm{OPT}\le\bigl((2-\beta)\rho-1\bigr)\,\mathrm{Wel}(x),
--   \qquad\text{equivalently}\qquad
--   \frac{\mathrm{OPT}}{\mathrm{Wel}(x)}\le\frac{2-\beta}{1-\beta}-\frac{1}{(1-\beta)\rho}.
--   $$
--
--   This improves the constant $(2-\beta)\rho-(1-\beta)$ of the corresponding bound derived directly from the argument of Proposition 2.6. The two agree when $\beta=0$, where the bound reduces to the exact value-ratio bound $\mathrm{OPT}/\mathrm{Wel}\le2-1/\rho$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A sharper value-ratio price-of-anarchy bound for approximate equilibria** (Definition 2.5,
p. 9, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9, and its proof in
Section A.1, p. 26). Let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β < 1` on
an instance with nonnegative values whose positive values on each item are within a factor
`ρ ≥ 1` of each other (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`). Then
`(1 - β) ρ · OPT ≤ ((2 - β) ρ - 1) · Wel(x)`, i.e.
`OPT / Wel(x) ≤ (2 - β)/(1 - β) - 1/((1 - β) ρ)`. This improves the constant `(2 - β) ρ - (1 - β)`. -/
theorem approx_poa_value_ratio_strong {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (1 - β) * ρ * I.optAllocWelfare ≤ ((2 - β) * ρ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
