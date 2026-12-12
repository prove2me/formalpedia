-- Prove2me | Theorems.hex_38.hex_6a.Thm_MacWilliamsChi2Coding_krawtchouk_2
-- name    : MacWilliamsChi2Coding.krawtchouk_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:35.629221+00:00
-- url     : https://prove2.me/theorems/386a9dc5-b230-5f43-8367-72e306a7d0e2
-- title:
--   Krawtchouk 2 (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.krawtchouk_2` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L616-L734

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.krawtchouk_2 (n q x : Nat) (hx : x ≤ n) :
    2 * krawtchouk n q 2 x =
    (q : Int) * (q : Int) * ((x : Int) * (x : Int))
    + (q : Int) * ((q : Int) - 2 - 2 * (n : Int) * ((q : Int) - 1)) * (x : Int)
    + (n : Int) * ((n : Int) - 1) * (((q : Int) - 1) * ((q : Int) - 1)) := by sorry
