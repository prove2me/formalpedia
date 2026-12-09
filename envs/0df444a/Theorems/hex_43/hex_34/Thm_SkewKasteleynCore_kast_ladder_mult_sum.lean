-- Prove2me | Theorems.hex_43.hex_34.Thm_SkewKasteleynCore_kast_ladder_mult_sum
-- name    : SkewKasteleynCore.kast_ladder_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:06:44.540763+00:00
-- url     : https://prove2.me/theorems/4334148b-7fdf-52b0-83ff-2d3d13f8e7f2
-- title:
--   Kast ladder mult sum (ARR-2026-5RGTY9X0V18VCTZ2)
-- statement:
--   Formalized theorem `SkewKasteleynCore.kast_ladder_mult_sum` from **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L88-L90

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.kast_ladder_mult_sum (n : Nat) (hn : 1 ≤ n) :
    (2 * n - 2) + 2 = 2 * n := by sorry
