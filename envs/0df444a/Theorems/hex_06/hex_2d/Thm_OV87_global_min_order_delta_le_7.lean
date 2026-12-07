-- Prove2me | Theorems.hex_06.hex_2d.Thm_OV87_global_min_order_delta_le_7
-- name    : OV87.global_min_order_delta_le_7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:29:20.951743+00:00
-- url     : https://prove2.me/theorems/062dcb32-b75c-5410-88b2-4f52bafcdde5
-- title:
--   Global Minimum Order Elimination for $\Delta \ge 8$ on $n \le 13$ Vertices
-- statement:
--   For every graph on $n \le 13$ vertices with maximum degree $\Delta \ge 8$:
--
--   $$\left\lfloor\frac{3\Delta}{2}\right\rfloor + 1 \;>\; n - 2.$$
--
--   Since every connected graph satisfies $b(G) \le n - 2$, this analytically eliminates all $\Delta \ge 8$ on $n \le 13$, forming part of the proof that $n = 14$ (the Fano biplane $G_7$) is the exact global minimum order of any counterexample to Teschner's conjecture.
--
--   **Formalization Note** Exact integer arithmetic over `Nat` (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L345-L347

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.global_min_order_delta_le_7 (n Δ : Nat) (hn : n ≤ 13) (hΔ : Δ ≥ 8) :
    (3 * Δ) / 2 + 1 > n - 2 := by sorry
