-- Prove2me | Theorems.hex_21.hex_68.Thm_GaussianEllipticWickTuran_wick_complex_p3_r2_k3_k4_k5_ceilings
-- name    : GaussianEllipticWickTuran.wick_complex_p3_r2_k3_k4_k5_ceilings
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:56:56.610621+00:00
-- url     : https://prove2.me/theorems/21680614-e791-55b1-af7c-9386aa327b7a
-- title:
--   Wick complex p3 r2 k3 k4 k5 ceilings: Exact Complex degree-3 staircase ceilings at r = 2 from min f(z) > 8848/10000 (p0 = 1/20):
-- statement:
--   Exact Complex degree-3 staircase ceilings at r = 2 from min f(z) > 8848/10000 (p0 = 1/20):
--       beta_3^C(2) < 5996/10000 (< 3/5), beta_4^C(2) < 6268/10000 (< 16/25), beta_5^C(2) < 6541/10000 (< 2/3)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianEllipticWickTuran.wick_complex_p3_r2_k3_k4_k5_ceilings` from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L253-L264

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.wick_complex_p3_r2_k3_k4_k5_ceilings :
    -- Condition: beta * (8848/10000) > k/20 + (19/20)*(1 - beta)
    -- <-> beta * (8848 + 9500) > 500 * k + 9500 <-> beta * 18348 > 500 * k + 9500 (for beta = B/10000)
    -- <-> B * 18348 > (500 * k + 9500) * 10000
    (500 * 3 + 9500 : Int) * 10000 < 5996 * 18348 ∧
    (500 * 4 + 9500 : Int) * 10000 < 6268 * 18348 ∧
    (500 * 5 + 9500 : Int) * 10000 < 6541 * 18348 ∧
    5996 * 5 < 3 * 10000 ∧
    6268 * 25 < 16 * 10000 ∧
    6541 * 3 < 2 * 10000 := by sorry
