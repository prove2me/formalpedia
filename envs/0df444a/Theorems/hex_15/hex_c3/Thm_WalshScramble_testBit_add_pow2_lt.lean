-- Prove2me | Theorems.hex_15.hex_c3.Thm_WalshScramble_testBit_add_pow2_lt
-- name    : WalshScramble.testBit_add_pow2_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:32:55.483786+00:00
-- url     : https://prove2.me/theorems/15c3ef21-0c1d-5fe1-a0b8-6b0bff53f455
-- title:
--   Test Bit add pow2 lt (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.testBit_add_pow2_lt` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L296-L309

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.testBit_add_pow2_lt (a b j : Nat) (hj : j < b) :
    Nat.testBit (a + 2 ^ b) j = Nat.testBit a j := by sorry
