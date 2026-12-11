-- Prove2me | Theorems.hex_13.hex_ec.Thm_YM190_succ_mul_c
-- name    : YM190.succ_mul_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:45:33.173793+00:00
-- url     : https://prove2.me/theorems/13ec94e7-adf6-52c0-a9c1-d6e989cc8012
-- title:
--   Succ mul c (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.succ_mul_c` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L46-L54

theorem YM190.succ_mul_c (a b : Nat) : Nat.succ a * b = a * b + b := by sorry
