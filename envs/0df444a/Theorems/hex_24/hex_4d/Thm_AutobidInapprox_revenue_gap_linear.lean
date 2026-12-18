-- Prove2me | Theorems.hex_24.hex_4d.Thm_AutobidInapprox_revenue_gap_linear
-- name    : AutobidInapprox.revenue_gap_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:07:10.226639+00:00
-- url     : https://prove2.me/theorems/244d196e-d8b6-51f7-a6db-a5b00e16a514
-- title:
--   Revenue-optimal autobidding equilibria are NP-hard to approximate within $C\cdot nk$
-- statement:
--   This is a quantitative form of the revenue inapproximability behind Theorem 3.10 and Corollaries 3.11–3.12 of the source. The approximation factor is allowed to grow linearly in the instance size.
--
--   Fix a constant $C\ge 1$. Consider plain autobidding instances: $n\ge 1$ autobidders, $k$ items, multiplier bound $M\ge 1$, nonnegative rational values, and no reserve prices. The following promise problem is NP-hard for some threshold $s>0$:
--
--   - **YES:** the instance has an autobidding equilibrium $(m,x)$ with revenue
--   $$\mathrm{Rev}(m,x)\ \ge\ \max\bigl(1,\;C\cdot n k\bigr)\cdot s.$$
--   - **NO:** every autobidding equilibrium of the instance has revenue below $s$.
--
--   So no polynomial-time algorithm can compute an equilibrium whose revenue is within a factor $C\cdot nk$ of the revenue-optimal equilibrium, unless P = NP. The constant-factor statement (Theorem 3.10) and the polylogarithmic one (Corollary 3.11) follow because $\rho\le\rho\,nk$ and $\log(nk)\le nk$. The polynomial factor of Corollary 3.12 follows because $(nk)^1\le nk$. These consequences hold whenever an equilibrium has positive revenue, which forces $nk\ge 1$.
--
--   **Formalization Note** The statement is `EqApproxHard Code.Valid .revenue (fun c => C * (n*k))`, with NP-hardness taken with respect to Cook's polynomial-time reductions on binary encodings, exactly as in the mission's goal statements.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 3.10 and Corollaries 3.11-3.12, pp. 15-16 (revenue gap from the circuit-gadget reduction of Lemma 3.13, Section 3.3)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

theorem revenue_gap_linear (C : ℝ) (hC : 1 ≤ C) :
    EqApproxHard Code.Valid .revenue (fun c => C * ((c.n : ℝ) * c.k)) := by sorry

end AutobidInapprox
