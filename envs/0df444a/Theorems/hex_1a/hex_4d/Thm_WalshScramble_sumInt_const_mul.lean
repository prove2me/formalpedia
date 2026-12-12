-- Prove2me | Theorems.hex_1a.hex_4d.Thm_WalshScramble_sumInt_const_mul
-- name    : WalshScramble.sumInt_const_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:30:55.734519+00:00
-- url     : https://prove2.me/theorems/1a4d7be5-4ca4-5bf9-af62-519cb2e91ced
-- title:
--   Sum Int const mul (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.sumInt_const_mul` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L175-L180

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.sumInt_const_mul (m : Nat) (c : Int) (f : Nat → Int) :
    sumInt m (fun i => c * f i) = c * sumInt m f := by sorry
