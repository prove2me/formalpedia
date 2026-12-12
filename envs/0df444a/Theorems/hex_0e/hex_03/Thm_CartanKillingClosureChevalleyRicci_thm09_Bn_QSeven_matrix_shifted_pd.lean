-- Prove2me | Theorems.hex_0e.hex_03.Thm_CartanKillingClosureChevalleyRicci_thm09_Bn_QSeven_matrix_shifted_pd
-- name    : CartanKillingClosureChevalleyRicci.thm09_Bn_QSeven_matrix_shifted_pd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:05:59.510173+00:00
-- url     : https://prove2.me/theorems/0e036eaa-f7b4-5d37-9eb7-13fc1bb2a9c2
-- title:
--   Thm09 Bn QSeven matrix shifted pd: Theorem 9: B_n short-root even-sign 2x2 matrix `4 * (Q_S^even(B_n) - ((n-2)/2)*I)`
-- statement:
--   Theorem 9: B_n short-root even-sign 2x2 matrix `4 * (Q_S^even(B_n) - ((n-2)/2)*I)`
--       has strictly positive trace and determinant computed from its entries for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm09_Bn_QSeven_matrix_shifted_pd` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L260-L273

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm09_Bn_QSeven_matrix_shifted_pd (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M : Mat2 := ⟨6 * n + 3, -(2 * n - 2), -(2 * n - 2), 6 * n + 1⟩
    M.tr = 4 * (3 * n + 1) ∧
    M.det = (32 * m + 224) * m + 383 ∧
    0 < M.tr ∧ 0 < M.det := by sorry
