-- Prove2me | Theorems.hex_29.hex_d5.Thm_RectangularKroneckerSharp_sharp_pole_gap_case3_three_nonscalar_m_ge_6
-- name    : RectangularKroneckerSharp.sharp_pole_gap_case3_three_nonscalar_m_ge_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:56.396561+00:00
-- url     : https://prove2.me/theorems/29d5f13d-180f-5e58-a7f5-eb89807d471a
-- title:
--   Sharp pole gap case3 three nonscalar m ge 6: **Sharp Case 3 (All Three Factors Non-Scalar, `m >= 6`):**
-- statement:
--   **Sharp Case 3 (All Three Factors Non-Scalar, `m >= 6`):**
--       Since `3*m^2 - (A + B + C) >= 6*(m - 1)`,
--       `P(1) - P(g) >= 2*(m - 3)*(m - 1) > m^2 - 2*m + 2` unconditionally for ALL `m >= 6`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.sharp_pole_gap_case3_three_nonscalar_m_ge_6` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L226-L250

theorem RectangularKroneckerSharp.sharp_pole_gap_case3_three_nonscalar_m_ge_6 (m A B C dimV : Int) (hm : m ≥ 6)
    (hcs : 3 * dimV ≤ m * (A + B + C))
    (hA : A ≤ m * m - 2 * (m - 1))
    (hB : B ≤ m * m - 2 * (m - 1))
    (hC : C ≤ m * m - 2 * (m - 1)) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3)) ≥
    2 * ((m - 3) * (m - 1)) ∧
    2 * ((m - 3) * (m - 1)) > m * m - 2 * m + 2 := by sorry
