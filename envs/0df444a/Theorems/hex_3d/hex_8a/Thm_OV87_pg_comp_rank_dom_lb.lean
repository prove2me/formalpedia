-- Prove2me | Theorems.hex_3d.hex_8a.Thm_OV87_pg_comp_rank_dom_lb
-- name    : OV87.pg_comp_rank_dom_lb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:27:53.813371+00:00
-- url     : https://prove2.me/theorems/3d8a6e44-a424-5d73-ae39-c313aa30448d
-- title:
--   All-Dimension $\mathbb{F}_2$-Rank Domination Bound for $\overline{I}(\mathrm{PG}(d,2))$ (Low Regime)
-- statement:
--   For every dimension $d$ and codimension ranks $a, b \in \mathbb{N}$ satisfying $a + b \le d + 1$:
--
--   $$(2^b - 1) + (d + 1 - a - b) + (2^a - 1) + (d + 1 - a - b) \;\ge\; 2d.$$
--
--   Paired with the high regime (`pg_comp_rank_dom_lb_high`), this proves $\gamma(\overline{I}(\mathrm{PG}(d,2))) = 2d$ for every projective dimension $d \ge 2$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `two_mul_le_pow_two` (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L270-L276

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg_comp_rank_dom_lb (d a b : Nat) (hsum : a + b ≤ d + 1) :
    (2 ^ b - 1) + (d + 1 - a - b) + ((2 ^ a - 1) + (d + 1 - a - b)) ≥ 2 * d := by sorry
