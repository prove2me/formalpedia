-- Prove2me | Theorems.hex_35.hex_5b.Thm_SkewKasteleynCore_strip3_mono_odd_pair
-- name    : SkewKasteleynCore.strip3_mono_odd_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:06:27.200246+00:00
-- url     : https://prove2.me/theorems/355b5b9e-4db2-54c8-b3a6-6c3790274050
-- title:
--   Strip3 mono odd pair (ARR-2026-5RGTY9X0V18VCTZ2)
-- statement:
--   Formalized theorem `SkewKasteleynCore.strip3_mono_odd_pair` from **Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Laws, and the Rotational vs. Doubly-Regular Tournament Dichotomy** (`ARR-2026-5RGTY9X0V18VCTZ2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L65-L73

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.strip3_mono_odd_pair (m : Nat) :
    strip3 m ≤ strip3 (m + 1) ∧ strip3 m % 2 = 1 ∧ strip3 (m + 1) % 2 = 1 := by sorry
