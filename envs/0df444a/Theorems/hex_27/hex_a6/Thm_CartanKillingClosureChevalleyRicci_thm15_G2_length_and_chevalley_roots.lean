-- Prove2me | Theorems.hex_27.hex_a6.Thm_CartanKillingClosureChevalleyRicci_thm15_G2_length_and_chevalley_roots
-- name    : CartanKillingClosureChevalleyRicci.thm15_G2_length_and_chevalley_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:56.76712+00:00
-- url     : https://prove2.me/theorems/27a6d28f-7955-5240-839e-bee2cc2a1e4b
-- title:
--   Thm15 G2 length and chevalley roots: Theorem 15: Exact algebraic discriminants and root localizations for weighted G_2
-- statement:
--   Theorem 15: Exact algebraic discriminants and root localizations for weighted G_2
--       (root-length gamma = 3 and canonical Chevalley N^2 in {1, 4, 9}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm15_G2_length_and_chevalley_roots` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L403-L415

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm15_G2_length_and_chevalley_roots :
    -- Exact reduced discriminant of 21168 x^2 - 48972 x + 11659 = 0:
    ((12243 : Int) * 12243 - 5292 * 11659 = 88191621) ∧
    (let pLen (a b : Int) := 21168 * a * a - 48972 * a * b + 11659 * b * b
     let pChevS (a b : Int) := 29635200 * a * a * a - 323969352 * a * a * b
         - 456829534 * a * b * b + 4403653469 * b * b * b
     let pChevL (a b : Int) := 4200 * a * a + 6214 * a * b - 31571 * b * b
     pLen 269459 1000000 > 0 ∧ pLen 269460 1000000 < 0 ∧
     pChevS (-3749427) 1000000 < 0 ∧ pChevS (-3749426) 1000000 > 0 ∧
     pChevL (-3579508) 1000000 > 0 ∧ pChevL (-3579507) 1000000 < 0) := by sorry
