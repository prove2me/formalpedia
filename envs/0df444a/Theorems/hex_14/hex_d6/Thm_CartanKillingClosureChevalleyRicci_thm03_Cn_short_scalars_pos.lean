-- Prove2me | Theorems.hex_14.hex_d6.Thm_CartanKillingClosureChevalleyRicci_thm03_Cn_short_scalars_pos
-- name    : CartanKillingClosureChevalleyRicci.thm03_Cn_short_scalars_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:25.408339+00:00
-- url     : https://prove2.me/theorems/14d6d5a7-16e4-53ef-a2c5-85cb6ec9c90f
-- title:
--   Thm03 Cn short scalars pos: Theorem 3: All four scalar irreps inside M^(e1+e2)(C_n) are strictly positive for all n >= 3,
-- statement:
--   Theorem 3: All four scalar irreps inside M^(e1+e2)(C_n) are strictly positive for all n >= 3,
--       strictly exceeding the negative long-root curvature -1/4 + 1/(n(n+1)) < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm03_Cn_short_scalars_pos` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L155-L163

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm03_Cn_short_scalars_pos (n : Int) (hn : 3 ≤ n) :
    0 < 9 * n - 11 ∧ 0 < 9 * n - 5 ∧ 0 < 5 * n - 1 ∧
    4 * (n * (n + 1)) > 16 := by sorry
