-- Prove2me | Theorems.hex_02.hex_e5.Thm_OV87_pg32_comp_gamma_le_6
-- name    : OV87.pg32_comp_gamma_le_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:27:01.177134+00:00
-- url     : https://prove2.me/theorems/02e5bd76-a89c-5fbb-81a6-f6175ba2e1d3
-- title:
--   Domination Upper Bound $\gamma(\overline{I}(\mathrm{PG}(3,2))) \le 6$
-- statement:
--   The explicit 6-vertex set `[0, 1, 3]` / `[7, 1, 3]` dominates the 8-regular complement incidence graph $\overline{I}(\mathrm{PG}(3,2))$.\n\n**Formalization Note** Explicit bitmask witness (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L200-L202

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_comp_gamma_le_6 :
    dominatesBip compMask compMask [0, 1, 3] [7, 1, 3] = true := by sorry
