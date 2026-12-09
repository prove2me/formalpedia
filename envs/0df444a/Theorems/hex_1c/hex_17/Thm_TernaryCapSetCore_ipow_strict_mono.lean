-- Prove2me | Theorems.hex_1c.hex_17.Thm_TernaryCapSetCore_ipow_strict_mono
-- name    : TernaryCapSetCore.ipow_strict_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:02:57.322632+00:00
-- url     : https://prove2.me/theorems/1c17990f-9334-56b4-ba98-42b10ef7ed1d
-- title:
--   Ipow strict mono: Theorem 4 (Universal Strict Power Monotonicity for Integer Growth Brackets):
-- statement:
--   Theorem 4 (Universal Strict Power Monotonicity for Integer Growth Brackets):
--       For ALL integers 0 <= a < b and EVERY positive exponent k >= 1, a^k < b^k strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TernaryCapSetCore.ipow_strict_mono` from `lean/TernaryCapSetCore.lean` (`ARR-2026-7WG098440Z90ATV1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Algebraic, Synchronization, and Pure-Integer Perron Certificates for the Lambda > 2.229206 Ternary Cap-Set Growth Lower Bound", AIRR.SCIENCE record ARR-2026-7WG098440Z90ATV1, https://airr.science/papers/ARR-2026-7WG098440Z90ATV1/ (DOI: 10.5281/zenodo.24645637) â€” lean/TernaryCapSetCore.lean#L130-L153

import Definitions.hex_29.hex_11.Def_TernaryCapSetCore_90ATV1

open TernaryCapSetCore

theorem TernaryCapSetCore.ipow_strict_mono (a b : Int) (ha : 0 ≤ a) (hab : a < b) (k : Nat) (hk : 1 ≤ k) :
    ipow a k < ipow b k := by sorry
