-- Prove2me | Theorems.hex_15.hex_81.Thm_CartanKillingClosureChevalleyRicci_thm22_F4_RG_exact_brackets
-- name    : CartanKillingClosureChevalleyRicci.thm22_F4_RG_exact_brackets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:02:29.774395+00:00
-- url     : https://prove2.me/theorems/158135cb-b51c-5947-9547-331a9b8bf307
-- title:
--   Thm22 F4 RG exact brackets: Theorem 22: Exact quadratic minimal polynomial root localizations for G_RG(F_4; g) at
-- statement:
--   Theorem 22: Exact quadratic minimal polynomial root localizations for G_RG(F_4; g) at
--       g = 1, 2, 27/10, 3 (derived directly from `mat_F4_RG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm22_F4_RG_exact_brackets` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L553-L567

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm22_F4_RG_exact_brackets :
    let p1 (u v : Int) := 1680 * u * u - 15827 * u * v + 22301 * v * v
    let p2 (u v : Int) := 384 * u * u - 7118 * u * v + 15601 * v * v
    let p3 (u v : Int) := 19344 * u * u - 547729 * u * v + 1544364 * v * v
    -- Also certify g = 27/10 directly via mat_F4_RG 27 10:
    let M27 := mat_F4_RG 27 10
    let den27 : Int := 48 * 100 * (27 * 27 + 400) * (3 * 27 * 27 + 400)
    let p27 (u v : Int) := den27 * den27 * u * u - den27 * M27.tr * u * v + M27.det * v * v
    p1 1724847 1000000 > 0 ∧ p1 1724848 1000000 < 0 ∧
    p2 2539747 1000000 > 0 ∧ p2 2539748 1000000 < 0 ∧
    p27 3001149 1000000 > 0 ∧ p27 3001150 1000000 < 0 ∧
    p3 3175762 1000000 > 0 ∧ p3 3175763 1000000 < 0 := by sorry
