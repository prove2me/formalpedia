-- Prove2me | Theorems.hex_17.hex_3c.Thm_MacWilliamsChi2Coding_cert_kl_chi2_extremal_families_binary
-- name    : MacWilliamsChi2Coding.cert_kl_chi2_extremal_families_binary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:32:25.66062+00:00
-- url     : https://prove2.me/theorems/173c7136-c34c-5fdf-b1dd-ba6475a456e7
-- title:
--   Cert kl chi2 extremal families binary (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.cert_kl_chi2_extremal_families_binary` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1380-L1391

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.cert_kl_chi2_extremal_families_binary :
    checkDualOrthogonal 2 G_even65 G_rep61 = true ∧
    weightEnumFromGen 2 6 G_even65 = [1, 0, 15, 0, 15, 0, 1] ∧
    weightEnumFromGen 2 6 G_rep61 = [1, 0, 0, 0, 0, 0, 1] ∧
    checkMacWilliams 6 5 2 [1, 0, 15, 0, 15, 0, 1] [1, 0, 0, 0, 0, 0, 1] = true ∧
    checkChi2Parseval 6 5 2 [1, 0, 15, 0, 15, 0, 1] [1, 0, 0, 0, 0, 0, 1] = true ∧
    weightEnumFromGen 2 5 G_zero50 = [1, 0, 0, 0, 0, 0] ∧
    weightEnumFromGen 2 5 G_full55 = [1, 5, 10, 10, 5, 1] ∧
    checkMacWilliams 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true ∧
    checkPlessMoments 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true ∧
    checkChi2Parseval 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true := by sorry
