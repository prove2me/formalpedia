-- Prove2me | Theorems.hex_21.hex_ae.Thm_SkewKasteleynCore_gauge_vertical_edge
-- name    : SkewKasteleynCore.gauge_vertical_edge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:06:09.673227+00:00
-- url     : https://prove2.me/theorems/21ae6d0c-ece1-52f5-a42a-b1cf46c021b5
-- title:
--   Gauge vertical edge: (c) Vertical edge gauge: delta(r,c) * delta(r+1,c) = (-1)^c
-- statement:
--   (c) Vertical edge gauge: delta(r,c) * delta(r+1,c) = (-1)^c.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewKasteleynCore.gauge_vertical_edge` from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L34-L41

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.gauge_vertical_edge (r c : Nat) :
    (r * c + (r + 1) * c) % 2 = c % 2 := by sorry
