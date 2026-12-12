-- Prove2me | Theorems.hex_19.hex_2d.Thm_MacWilliamsChi2Coding_cert_ext_hamming_8_4_4_self_dual_two_weight
-- name    : MacWilliamsChi2Coding.cert_ext_hamming_8_4_4_self_dual_two_weight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:32:04.121652+00:00
-- url     : https://prove2.me/theorems/192d311d-707f-5097-97b8-8b09c2b8f0c3
-- title:
--   Cert ext hamming 8 4 4 self dual two weight (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.cert_ext_hamming_8_4_4_self_dual_two_weight` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1353-L1360

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.cert_ext_hamming_8_4_4_self_dual_two_weight :
    checkDualOrthogonal 2 G_extHamming84 G_extHamming84 = true ∧
    weightEnumFromGen 2 8 G_extHamming84 = [1, 0, 0, 0, 14, 0, 0, 0, 1] ∧
    checkMacWilliams 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    checkPlessMoments 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    checkChi2Parseval 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    bdDefect 4 8 [(4, 14), (8, 1)] = 0 := by sorry
