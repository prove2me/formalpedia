-- Prove2me | Theorems.hex_28.hex_3c.Thm_TapeMulV2_newtonStep_ge_self_iff
-- name    : TapeMulV2.newtonStep_ge_self_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:44.289827+00:00
-- url     : https://prove2.me/theorems/283cc1d6-3ee1-584f-9129-4f83ed17774c
-- title:
--   Newton Step ge self iff: Theorem 3.1(b): Exact fixed-point / stopping equivalence:
-- statement:
--   Theorem 3.1(b): Exact fixed-point / stopping equivalence:
--       newtonStep N s >= s  <->  s^2 <= N  (for all s >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.newtonStep_ge_self_iff` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1096-L1110

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonStep_ge_self_iff (N s : Nat) (hs : 0 < s) :
    s ≤ newtonStep N s ↔ s * s ≤ N := by sorry
