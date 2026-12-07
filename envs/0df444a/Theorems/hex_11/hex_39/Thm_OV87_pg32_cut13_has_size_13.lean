-- Prove2me | Theorems.hex_11.hex_39.Thm_OV87_pg32_cut13_has_size_13
-- name    : OV87.pg32_cut13_has_size_13
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:26:43.68324+00:00
-- url     : https://prove2.me/theorems/113929c7-8647-5f0b-9120-152d8fb4d605
-- title:
--   Exact Size 13 of the Flag-Isolating Cut in $I(\mathrm{PG}(3,2))$
-- statement:
--   The flag-isolating edge cut (`cut13A`, `cut13B`) removes exactly $13 = 2\Delta - 1$ edges from the 105-edge graph $I(\mathrm{PG}(3,2))$.\n\n**Formalization Note** Exact edge-count difference via `decide` (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L147-L151

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_cut13_has_size_13 :
    let orig := ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0
    let rem  := ((List.range 15).map (fun i => popcount15 (cut13A i))).foldl (· + ·) 0
    orig - rem = 13 := by sorry
