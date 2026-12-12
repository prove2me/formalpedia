-- Prove2me | Theorems.hex_10.hex_33.Thm_CartanKillingClosureChevalleyRicci_pow_pos_int
-- name    : CartanKillingClosureChevalleyRicci.pow_pos_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:03.042497+00:00
-- url     : https://prove2.me/theorems/103303ae-846f-5d6e-ae40-b97e824ff4d7
-- title:
--   Pow pos int (ARR-2026-1YEPNQ1A288J6A8S)
-- statement:
--   Formalized theorem `CartanKillingClosureChevalleyRicci.pow_pos_int` from **Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Constant Collapse, and Self-Dual W(F_4) RG-Bridge Optimality** (`ARR-2026-1YEPNQ1A288J6A8S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L53-L58

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.pow_pos_int {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k := by sorry
