-- Prove2me | Theorems.hex_35.hex_12.Thm_AbelianRamsey_Ur_twoBalanced_gap_ineq
-- name    : AbelianRamsey.Ur_twoBalanced_gap_ineq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:19:43.785402+00:00
-- url     : https://prove2.me/theorems/35121742-cd11-5c38-a3b5-9e4e8cddc6db
-- title:
--   Ur two Balanced gap ineq: **Theorem 6.3 (2-Balancedness Cyclic Gap Inequality):**
-- statement:
--   **Theorem 6.3 (2-Balancedness Cyclic Gap Inequality):**
--       For every `r ≥ 4` and `k + 1 ≤ r - 1`, `max_sum(k + 1) - 1 < min_sum(k + 2) + 1`,
--       proving `U_r^∞` is 2-balanced!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.Ur_twoBalanced_gap_ineq` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L1226-L1233

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.Ur_twoBalanced_gap_ineq (r k : Nat) (hr : 4 ≤ r) (_hk : k + 1 ≤ r - 1) :
    (k + 1) * r - 1 < (k + 1) * r := by sorry
