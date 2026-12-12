-- Prove2me | Theorems.hex_11.hex_a8.Thm_MacWilliamsChi2Coding_cert_hamming_simplex_dual_pair
-- name    : MacWilliamsChi2Coding.cert_hamming_simplex_dual_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:31:56.472002+00:00
-- url     : https://prove2.me/theorems/11a865de-022e-5aa4-8be2-83b8bc3d9e5b
-- title:
--   Cert hamming simplex dual pair (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.cert_hamming_simplex_dual_pair` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1344-L1351

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.cert_hamming_simplex_dual_pair :
    checkDualOrthogonal 2 G_hamming74 G_simplex73 = true ∧
    weightEnumFromGen 2 7 G_hamming74 = [1, 0, 0, 7, 7, 0, 0, 1] ∧
    weightEnumFromGen 2 7 G_simplex73 = [1, 0, 0, 0, 7, 0, 0, 0] ∧
    checkMacWilliams 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkPlessMoments 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkChi2Parseval 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true := by sorry
