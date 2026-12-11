-- Prove2me | Theorems.hex_25.hex_4b.Thm_TapeMulV2_pellPair_pos
-- name    : TapeMulV2.pellPair_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:58:12.961562+00:00
-- url     : https://prove2.me/theorems/254ba943-64ed-5e99-bd03-56137c827518
-- title:
--   Pell Pair pos (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.pellPair_pos` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1325-L1330

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.pellPair_pos (j : Nat) : (pellPair j).2 ≤ (pellPair j).1 ∧ 1 ≤ (pellPair j).2 := by sorry
