-- Prove2me | Theorems.hex_34.hex_f5.Thm_MacWilliamsChi2Coding_Q_mul_le_mul_of_nonneg_left
-- name    : MacWilliamsChi2Coding.Q.mul_le_mul_of_nonneg_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:31:26.576406+00:00
-- url     : https://prove2.me/theorems/34f53769-7d5a-5c4b-ab50-59f36e0e39fe
-- title:
--   Mul le mul of nonneg left (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.Q.mul_le_mul_of_nonneg_left` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1076-L1093

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.Q.mul_le_mul_of_nonneg_left {c a b : Q} (hc : Q.le (Q.ofNat 0) c) (hab : Q.le a b) :
    Q.le (Q.mul c a) (Q.mul c b) := by sorry
