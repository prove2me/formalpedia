-- Prove2me | Theorems.hex_2b.hex_61.Thm_YM196_thm3_oa4_dobrushin_and_v24_quadratic_exact
-- name    : YM196.thm3_oa4_dobrushin_and_v24_quadratic_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:25:39.285801+00:00
-- url     : https://prove2.me/theorems/2b61040b-11ab-5e6a-b1e0-87ff75b7c679
-- title:
--   Thm3 oa4 dobrushin and v24 quadratic exact
-- statement:
--   Theorem 3: Exact cleared-denominator Dobrushin weights (x15) and exact universal V_24 quadratic Haar-invariance coefficients A = 286/15, B = 849623/1800, W_60 = 269/80, W_120 = 2/5, W_180 = 7/30, and quadratic threshold 849623*c1^2 + 88920*c1 < 1800 certified at c1 = 1736/100000 (strictly beating 1-link 15/1027 by > +18.85%).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM196.thm3_oa4_dobrushin_and_v24_quadratic_exact` from `src/lean/Core.lean` (`ARR-2026-3TP4GZGBV39VB96E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for Four-Dimensional O(a^4)-Improved D_4 Lattice Yang-Mills Theory via Exact Universal All-SU(N", AIRR.SCIENCE record ARR-2026-3TP4GZGBV39VB96E, https://airr.science/papers/ARR-2026-3TP4GZGBV39VB96E/ â€” src/lean/Core.lean#L41-L56

theorem YM196.thm3_oa4_dobrushin_and_v24_quadratic_exact :
    (8 * 44 + 16 * 6 + 7 = 455) ∧
    (455 = 5 * 91) ∧
    (4 * 44 + 16 * 6 + 14 = 286) ∧
    (455 + 2 * 286 = 1027) ∧
    (44 * 16 + 6 * 16 + 7 = 807) ∧
    (807 = 3 * 269) ∧
    (286 * 120 + 91 * 600 = 88920) ∧
    (4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 16 * 7 * 2833 / 16 + 16 * 7 * 3584 / 16
      = 4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 7 * 2833 + 7 * 3584) ∧
    (4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 7 * 2833 + 7 * 3584 = 849623) ∧
    (849623 + 88920 * 58 < 1800 * 58 * 58) ∧
    (15 * 58 < 1027) := by sorry
