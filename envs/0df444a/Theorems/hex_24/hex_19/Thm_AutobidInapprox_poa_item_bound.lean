-- Prove2me | Theorems.hex_24.hex_19.Thm_AutobidInapprox_poa_item_bound
-- name    : AutobidInapprox.poa_item_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:45:21.455898+00:00
-- url     : https://prove2.me/theorems/24199d83-061c-55a3-b405-b4ce731ff816
-- title:
--   Per-item value bound and revenue $\le$ welfare at an autobidding equilibrium
-- statement:
--   These are the two inequalities behind the proof of [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd) (price of anarchy at most $2$; Section A.1).
--
--   Consider an autobidding instance with a nonempty finite set of autobidders $N$, items $S$, nonnegative values $v_{ij}\ge0$, and no reserve prices or signals. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium (Definition 2.1), and write $p_{ij}$ for the price autobidder $i$ pays per unit of item $j$, namely the highest competing bid $\max_{i'\ne i}m_{i'}v_{i'j}$. Then:
--
--   1. for every autobidder $i$ and item $j$,
--   $$v_{ij}\ \le\ \sum_{w\in N}x_{wj}\,\bigl(v_{wj}+p_{wj}\bigr);$$
--
--   2. revenue is at most welfare,
--   $$\sum_{i\in N}\sum_{j\in S}x_{ij}\,p_{ij}\ \le\ \sum_{i\in N}\sum_{j\in S}x_{ij}\,v_{ij}=\mathrm{LWel}(\boldsymbol x).$$
--
--   Item 1 is the per-item form of the paper's bound for an item $j$: either it is won exclusively by an autobidder $i^*(j)$ who values it most, or its price is at least $m_{i^*}v_{i^*j}\ge v_{i^*j}$. Item 2 is the RoS step: summing the constraints over all autobidders gives the last inequality in the display of Section A.1. Summing item 1 over the items, at a top-value autobidder $i^*(j)$, and then applying item 2 gives $\mathrm{OPT}\le2\,\mathrm{LWel}(\boldsymbol x)$.
--
--   **Formalization Note** The revenue here is $\sum_{i,j}x_{ij}p_{ij}$, the total payment. Under full allocation this equals the paper's $\sum_j p_j$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.1 (p. 26), proof of Proposition 2.6: the bound p_j >= v_{i*(j) j} for items not exclusively won by a top-value autobidder, and the RoS step sum_j p_j <= LWel(x)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Key steps of the proof of Proposition 2.6** (arXiv:2602.09110v1, Section A.1, p. 26). At an
autobidding equilibrium with no reserve prices and nonnegative values, every value of every item is
covered by what the winners of the item earn plus what they pay, and revenue is at most welfare. -/
theorem poa_item_bound {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (∀ i j, I.val i j ≤ ∑ w, x w j * (I.val w j + I.price m w j)) ∧
    I.revenue m x ≤ I.welfare x := by
  sorry
end AutobidInapprox
