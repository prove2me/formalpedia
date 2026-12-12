-- Prove2me | Theorems.hex_1a.hex_31.Thm_BesselTuranWronskianV3_tent_discrete_second_diff
-- name    : BesselTuranWronskianV3.tent_discrete_second_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:12:17.043993+00:00
-- url     : https://prove2.me/theorems/1a314efd-2b3d-5cdf-8387-a2e872dd75d4
-- title:
--   Tent discrete second diff: (2.2) Exact discrete Green's identity (telescoping of diff2 against any sequence c):
-- statement:
--   (2.2) Exact discrete Green's identity (telescoping of diff2 against any sequence c):
--       For any k0 in {1, 2}, count >= 1, s with s 0 = 0, and any c : Nat -> Int:
--       sum_{j=0}^{count-1} c(k0 + 2j) * diff2 s (k0 + 2j)
--         = sum_{j=0}^{count-1} [2*c(k) - c(k+2) - c(k-2)] * s(k) + boundary terms!
--       Specialized directly to our positive tent sequence c_k = tentCoeff m n k:
--         (i)  Positivity: tentCoeff m n (k0 + 2j) > 0 for every 0 <= j < count;
--         (ii) Exact Tent-Chebyshev identity for ALL 1 <= m < n and ALL s with s 0 = 0:
--              sum_{j=0}^{count-1} tentCoeff m n (k0 + 2j) * diff2 s (k0 + 2j) = q * s(p) - p * s(q);
--         (iii) Exact sharp sum constant:
--              6 * sum_{j=0}^{count-1} tentCoeff m n (k0 + 2j) * (k0 + 2j) = m * n * (n^2 - m^2)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.tent_discrete_second_diff` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L310-L550

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.tent_discrete_second_diff (m n k0 : Nat) (hm : 1 ≤ m) (hmn : m < n)
    (hk0 : (n - m) % 2 = 1 ∧ k0 = 1 ∨ (n - m) % 2 = 0 ∧ k0 = 2) :
    let count := (n + m - k0) / 2
    (∀ j, j < count -> 0 < tentCoeff m n (k0 + 2 * j)) ∧
    (∀ s : Nat -> Int, s 0 = 0 ->
      sumStep2 k0 count (fun k => tentCoeff m n k * diff2 s k) =
        ((n : Int) + (m : Int)) * s (n - m) - ((n : Int) - (m : Int)) * s (n + m)) ∧
    (6 * sumStep2 k0 count (fun k => tentCoeff m n k * (k : Int)) =
      (m : Int) * (n : Int) * ((n : Int) * (n : Int) - (m : Int) * (m : Int))) := by sorry
