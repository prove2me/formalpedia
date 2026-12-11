-- Prove2me | Theorems.hex_1d.hex_d7.Thm_RectangularKroneckerSharp_sq_add_int
-- name    : RectangularKroneckerSharp.sq_add_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:54:39.217341+00:00
-- url     : https://prove2.me/theorems/1dd77ba8-f1ca-5fa9-a302-0d33227a1fc1
-- title:
--   Sq add int (ARR-2026-33WGXHVSNW9TRRGK)
-- statement:
--   Formalized theorem `RectangularKroneckerSharp.sq_add_int` from **Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exact m = 3 Two-Class Decomposition, and Complete Zero-Holes Resolution for m = 4** (`ARR-2026-33WGXHVSNW9TRRGK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L47-L49

theorem RectangularKroneckerSharp.sq_add_int (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by sorry
