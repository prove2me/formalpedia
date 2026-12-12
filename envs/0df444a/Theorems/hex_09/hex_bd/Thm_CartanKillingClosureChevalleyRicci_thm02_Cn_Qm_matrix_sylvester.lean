-- Prove2me | Theorems.hex_09.hex_bd.Thm_CartanKillingClosureChevalleyRicci_thm02_Cn_Qm_matrix_sylvester
-- name    : CartanKillingClosureChevalleyRicci.thm02_Cn_Qm_matrix_sylvester
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:03:50.084882+00:00
-- url     : https://prove2.me/theorems/09bdad41-97f4-591f-a7ee-8cc3930d3838
-- title:
--   Thm02 Cn Qm matrix sylvester: Theorem 2: Symmetry and exact positivity of all three Sylvester leading principal
-- statement:
--   Theorem 2: Symmetry and exact positivity of all three Sylvester leading principal
--       minors computed directly from the 3x3 matrix `mat_Cn_Qm n` for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm02_Cn_Qm_matrix_sylvester` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L131-L153

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm02_Cn_Qm_matrix_sylvester (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M := mat_Cn_Qm n
    M.a12 = M.a21 ∧ M.a13 = M.a31 ∧ M.a23 = M.a32 ∧
    M.minor1 = 3 * (4 * m + 7) ∧
    M.minor2 = 3 * ((88 * m + 302) * m + 211) ∧
    M.minor3 = 36 * ((((88 * m + 726) * m + 2013) * m + 2173) * m + 798) ∧
    0 < M.minor1 ∧ 0 < M.minor2 ∧ 0 < M.minor3 := by sorry
