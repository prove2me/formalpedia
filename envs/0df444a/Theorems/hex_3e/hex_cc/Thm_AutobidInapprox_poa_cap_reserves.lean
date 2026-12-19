-- Prove2me | Theorems.hex_3e.hex_cc.Thm_AutobidInapprox_poa_cap_reserves
-- name    : AutobidInapprox.poa_cap_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:53:26.354259+00:00
-- url     : https://prove2.me/theorems/3ecc331b-a53f-56a4-a3a8-411cb6382532
-- title:
--   With reserves and arbitrary signals: $M\,\mathrm{OPT}\le(2M-1)\mathrm{Wel}$ for fully allocating equilibria
-- statement:
--   This result extends the $2-1/M$ price-of-anarchy bound of Proposition 2.6 to autobidding equilibria with arbitrary reserve prices and signals, provided every item is sold.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values and cap $M$, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). Suppose every item is fully allocated. Then
--
--   $$
--   M\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(M-1)\,\mathrm{Rev}(x)
--   \qquad\text{and}\qquad
--   M\,\mathrm{OPT}\le(2M-1)\,\mathrm{Wel}(x).
--   $$
--
--   Thus $\mathrm{OPT}/\mathrm{Wel}\le2-1/M$ whenever reserves and signals do not leave items unsold.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The `2 - 1/M` price-of-anarchy bound with arbitrary reserve prices and signals** (Definition
2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an autobidding
equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with nonnegative
values and cap `M ≥ 1`, and suppose every item is fully allocated. Then
`M (OPT - Wel(x)) ≤ (M - 1) Rev(x)` and `M · OPT ≤ (2M - 1) · Wel(x)`. -/
theorem poa_cap_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.M * (I.optAllocWelfare - I.welfare x) ≤ (I.M - 1) * I.revenue m x ∧
      I.M * I.optAllocWelfare ≤ (2 * I.M - 1) * I.welfare x := by
  sorry

end AutobidInapprox
