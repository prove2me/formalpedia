-- Prove2me | Theorems.hex_17.hex_c8.Thm_SkewKasteleynCore_kast_wheel_mult_sum
-- name    : SkewKasteleynCore.kast_wheel_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:07:19.859182+00:00
-- url     : https://prove2.me/theorems/17c8f519-e14a-5c3e-ae30-fbf893b5c15d
-- title:
--   Kast wheel mult sum (ARR-2026-5RGTY9X0V18VCTZ2)
-- statement:
--   Formalized theorem `SkewKasteleynCore.kast_wheel_mult_sum` from **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L108-L110

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.kast_wheel_mult_sum (m : Nat) (hm : 2 ≤ m) :
    (2 * m - 2) + 2 = 2 * m := by sorry
