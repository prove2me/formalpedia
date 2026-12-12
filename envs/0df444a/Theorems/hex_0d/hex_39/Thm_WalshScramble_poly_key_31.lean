-- Prove2me | Theorems.hex_0d.hex_39.Thm_WalshScramble_poly_key_31
-- name    : WalshScramble.poly_key_31
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:32:17.969111+00:00
-- url     : https://prove2.me/theorems/0d39cbda-be80-57eb-81af-603767e5acce
-- title:
--   Poly key 31 (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.poly_key_31` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L862-L912

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.poly_key_31 (m : Nat) (hm : 1 ≤ m) :
    (2 * m + 1) * (2 * m + 1) * (31 * m + 40) ≤ 4 * ((m + 1) * (m + 1)) * (31 * m + 9) := by sorry
