-- Prove2me | Theorems.hex_22.hex_86.Thm_CartanKillingClosureChevalleyRicci_thm05_Bn_Qodd_matrix_shifted_pd
-- name    : CartanKillingClosureChevalleyRicci.thm05_Bn_Qodd_matrix_shifted_pd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:04:20.077143+00:00
-- url     : https://prove2.me/theorems/2286b5b0-386d-5e52-af84-dd559bfae0e4
-- title:
--   Thm05 Bn Qodd matrix shifted pd: Theorem 5: B_n long-root odd-swap 2x2 matrix `Q_odd(B_n) - ((n-2)/2)*I` has strictly
-- statement:
--   Theorem 5: B_n long-root odd-swap 2x2 matrix `Q_odd(B_n) - ((n-2)/2)*I` has strictly
--       positive trace and determinant computed directly from its matrix entries for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm05_Bn_Qodd_matrix_shifted_pd` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L184-L203

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm05_Bn_Qodd_matrix_shifted_pd (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M := mat_Bn_Qodd_shifted n
    let den := 4 * (2 * n - 3)
    0 < den ∧
    M.tr = (2 * n - 3) * (8 * n + 3) ∧
    M.det = 4 * (2 * n - 3) * ((16 * m + 76) * m + 81) ∧
    0 < M.tr ∧ 0 < M.det := by sorry
