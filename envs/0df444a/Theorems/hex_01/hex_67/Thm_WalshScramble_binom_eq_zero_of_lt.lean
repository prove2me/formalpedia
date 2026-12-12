-- Prove2me | Theorems.hex_01.hex_67.Thm_WalshScramble_binom_eq_zero_of_lt
-- name    : WalshScramble.binom_eq_zero_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:31:53.684908+00:00
-- url     : https://prove2.me/theorems/0167a5f4-d36f-517c-b8d9-b9613d083e6c
-- title:
--   Binom eq zero of lt (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.binom_eq_zero_of_lt` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L618-L629

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.binom_eq_zero_of_lt (n k : Nat) (h : n < k) : binom n k = 0 := by sorry
