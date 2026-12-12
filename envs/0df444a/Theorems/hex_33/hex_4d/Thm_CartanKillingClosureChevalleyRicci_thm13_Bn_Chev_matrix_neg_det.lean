-- Prove2me | Theorems.hex_33.hex_4d.Thm_CartanKillingClosureChevalleyRicci_thm13_Bn_Chev_matrix_neg_det
-- name    : CartanKillingClosureChevalleyRicci.thm13_Bn_Chev_matrix_neg_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:14:27.39851+00:00
-- url     : https://prove2.me/theorems/334ddc61-3b95-5436-a394-96bcc1d7fc8b
-- title:
--   Thm13 Bn Chev matrix neg det: Theorem 13: Trace and strictly negative determinant computed directly from the 2x2
-- statement:
--   Theorem 13: Trace and strictly negative determinant computed directly from the 2x2
--       matrix `mat_Bn_Chev_QStriv n` for EVERY n >= 3, proving kappa_BE^cb(B_n^Chev) < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm13_Bn_Chev_matrix_neg_det` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L347-L377

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm13_Bn_Chev_matrix_neg_det (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let E := n * (17 * n ^ 2 - 32 * n + 14)
    let M := mat_Bn_Chev_QStriv n
    0 < E ∧
    M.tr = 5 * (4624 * n ^ 4 - 12223 * n ^ 3 + 10432 * n ^ 2 - 1858 * n - 1560) ∧
    M.det = -680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) ∧
    M.det < 0 := by sorry
