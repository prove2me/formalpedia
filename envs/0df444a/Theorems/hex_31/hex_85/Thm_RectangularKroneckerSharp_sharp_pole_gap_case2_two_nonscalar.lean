-- Prove2me | Theorems.hex_31.hex_85.Thm_RectangularKroneckerSharp_sharp_pole_gap_case2_two_nonscalar
-- name    : RectangularKroneckerSharp.sharp_pole_gap_case2_two_nonscalar
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:50.648801+00:00
-- url     : https://prove2.me/theorems/31853980-c476-54aa-b315-d50031553577
-- title:
--   Sharp pole gap case2 two nonscalar: **Sharp Case 2 (Exactly Two Non-Scalar Factors, `m >= 4`):**
-- statement:
--   **Sharp Case 2 (Exactly Two Non-Scalar Factors, `m >= 4`):**
--       With `2*dimV <= m*(A + B)` and `A, B <= m^2 - 2*(m - 1)`, `C = m^2`:
--       `P(1) - P(g) >= 2*(m - 2)*(m - 1) > m^2 - 2*m + 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.sharp_pole_gap_case2_two_nonscalar` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L193-L224

theorem RectangularKroneckerSharp.sharp_pole_gap_case2_two_nonscalar (m A B dimV : Int) (hm : m ≥ 4)
    (hV : 2 * dimV ≤ m * (A + B))
    (hA : A ≤ m * m - 2 * (m - 1)) (hB : B ≤ m * m - 2 * (m - 1)) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + m * m - 3)) ≥
    2 * ((m - 2) * (m - 1)) ∧
    2 * ((m - 2) * (m - 1)) > m * m - 2 * m + 2 := by sorry
