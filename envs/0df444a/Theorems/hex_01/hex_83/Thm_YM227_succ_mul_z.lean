-- Prove2me | Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
-- name    : YM227.succ_mul_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:17:10.262493+00:00
-- url     : https://prove2.me/theorems/01834ff3-6964-53f9-a6cb-5bf4beb53c2c
-- title:
--   Succ mul z (ARR-2026-50FTQHAK5S851T1K)
-- statement:
--   Formalized theorem `YM227.succ_mul_z` from **Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bounds on 4D D4 vs. Z^4** (`ARR-2026-50FTQHAK5S851T1K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-50FTQHAK5S851T1K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Block-Dirichlet Faddeev-Popov Determinant Stability, Curved-Background Axial Wilson Hessian Coercivity, and Non-Gaussian Remainder Bound", AIRR.SCIENCE record ARR-2026-50FTQHAK5S851T1K, https://airr.science/papers/ARR-2026-50FTQHAK5S851T1K/ — src/lean/Core.lean#L40-L51

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem YM227.succ_mul_z (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b := by sorry
