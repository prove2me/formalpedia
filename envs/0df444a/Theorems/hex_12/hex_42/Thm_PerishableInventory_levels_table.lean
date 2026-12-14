-- Prove2me | Theorems.hex_12.hex_42.Thm_PerishableInventory_levels_table
-- name    : PerishableInventory.levels_table
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:24:16.476774+00:00
-- url     : https://prove2.me/theorems/1242ace2-acfd-425a-8f11-a75474056eaf
-- title:
--   Table 3: the smallest numbers of levels for $4/3$ and $6/5$ guarantees
-- statement:
--   Table 1 of the paper gives the smallest number of levels $K\ge2$ for which the factor $\Gamma_K(m)$ of Theorem 4 is at most $4/3$, and at most $6/5$:
--
--   - shelf life $m$: $3$, $7$, $14$, $30$, $90$;
--   - levels for a $4/3$ factor: $4$, $5$, $6$, $7$, $9$;
--   - levels for a $6/5$ factor: $5$, $7$, $9$, $10$, $13$.
--
--   That is, for each listed pair $(m,K)$ and its factor $\gamma$, $\Gamma_K(m)\le\gamma$, while $\Gamma_{K'}(m)>\gamma$ for every $K'$ with $2\le K'<K$. By Theorem 4, the listed number of levels guarantees $C_K-B\le\gamma\,(C^*-B)$ for every demand distribution and cost vector covered by that theorem. In particular, four levels keep the cost within a factor $4/3$ of the optimum for a three-period shelf life, and nine levels do so for a ninety-period shelf life.
--
--   **Formalization Note** $\Gamma_K(m)$ is `menuFactor m K`, and the table is encoded as two lists of pairs $(m,K)$. Theorem 4 requires $K\ge2$, and with $K=1$ the guarantee is the base-stock factor $\gamma_\star\approx1.5422$ ($e/(e-1)$ in an earlier version), which exceeds both $4/3$ and $6/5$; the Lean statement therefore compares only with $2\le K'<K$.
--
--   In the current version of the paper, this is Table 1; the item title keeps its earlier number.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 5, Table 1 and the discussion after Theorem 4, pp. 22-23; Introduction, p. 3.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem levels_table :
    (∀ mK ∈ ([(3, 4), (7, 5), (14, 6), (30, 7), (90, 9)] : List (ℕ × ℕ)),
        menuFactor mK.1 mK.2 ≤ 4 / 3 ∧
          ∀ K : ℕ, 2 ≤ K → K < mK.2 → 4 / 3 < menuFactor mK.1 K) ∧
      ∀ mK ∈ ([(3, 5), (7, 7), (14, 9), (30, 10), (90, 13)] : List (ℕ × ℕ)),
        menuFactor mK.1 mK.2 ≤ 6 / 5 ∧
          ∀ K : ℕ, 2 ≤ K → K < mK.2 → 6 / 5 < menuFactor mK.1 K := by sorry

end PerishableInventory
