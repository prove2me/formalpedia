-- Prove2me | Theorems.hex_38.hex_92.Thm_RectangularKroneckerSharp_kronecker_exponent_ge_2
-- name    : RectangularKroneckerSharp.kronecker_exponent_ge_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:56:02.476467+00:00
-- url     : https://prove2.me/theorems/38920b15-50d9-5f20-9b41-17a79ed9dcb7
-- title:
--   Kronecker exponent ge 2
-- statement:
--   ============================================================ 3. Asymptotic Exponent, Schwinger Identity, m = 3 Split, & R_m^2 ============================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.kronecker_exponent_ge_2` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L272-L276

theorem RectangularKroneckerSharp.kronecker_exponent_ge_2 (m : Int) (hm : m ≥ 3) :
    m * (m * m) - 3 * (m * m) + 2 ≥ 2 := by sorry
