-- Prove2me | Theorems.hex_23.hex_69.Thm_TapeMulV2_newtonStep_ge_isqrt
-- name    : TapeMulV2.newtonStep_ge_isqrt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:59:19.537428+00:00
-- url     : https://prove2.me/theorems/236969c6-47ec-5a2c-befb-44dc65d93e18
-- title:
--   Newton Step ge isqrt: Theorem 3.1(a): Integer Newton step never undershoots floor(sqrt(N)) for s >= 1
-- statement:
--   Theorem 3.1(a): Integer Newton step never undershoots floor(sqrt(N)) for s >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.newtonStep_ge_isqrt` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1072-L1094

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonStep_ge_isqrt (N s r : Nat) (hs : 0 < s) (hr : r * r ≤ N) :
    r ≤ newtonStep N s := by sorry
