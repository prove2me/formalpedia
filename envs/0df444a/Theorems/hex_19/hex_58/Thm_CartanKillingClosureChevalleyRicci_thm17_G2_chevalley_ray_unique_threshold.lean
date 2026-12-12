-- Prove2me | Theorems.hex_19.hex_58.Thm_CartanKillingClosureChevalleyRicci_thm17_G2_chevalley_ray_unique_threshold
-- name    : CartanKillingClosureChevalleyRicci.thm17_G2_chevalley_ray_unique_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:15:18.808344+00:00
-- url     : https://prove2.me/theorems/1958e7ea-193f-5f6d-a2e5-5c064de73113
-- title:
--   Thm17 G2 chevalley ray unique threshold: Theorem 17: Exact linear Chevalley ray t in [0, 1] for G_2 (N^2 in {1, 4, 9}):
-- statement:
--   Theorem 17: Exact linear Chevalley ray t in [0, 1] for G_2 (N^2 in {1, 4, 9}):
--       P_{G_2}(t) = 335654 t^4 + 141525 t^3 + 27365 t^2 + 979 t - 387 has strictly positive
--       derivative P'_{G_2}(t) > 0 for every rational t = a/b >= 0, proving UNCONDITIONAL
--       UNIQUENESS of the positive threshold t_c(G_2) in (0.085171, 0.085172).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm17_G2_chevalley_ray_unique_threshold` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L432-L450

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm17_G2_chevalley_ray_unique_threshold (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    -- Cleared derivative b^3 * P'_{G_2}(a/b) > 0 for all a >= 0, b > 0:
    let dp := 1342616 * (a ^ 3) + 424575 * (a ^ 2 * b) + 54730 * (a * b ^ 2) + 979 * (b ^ 3)
    0 < dp ∧
    (let q (u v : Int) := 335654 * u ^ 4 + 141525 * u ^ 3 * v + 27365 * u ^ 2 * v ^ 2
        + 979 * u * v ^ 3 - 387 * v ^ 4
     q 0 1 < 0 ∧ q 85171 1000000 < 0 ∧ q 85172 1000000 > 0 ∧ q 1 1 > 0) := by sorry
