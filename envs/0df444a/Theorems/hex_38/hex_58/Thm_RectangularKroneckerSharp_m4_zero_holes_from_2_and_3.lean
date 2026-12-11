-- Prove2me | Theorems.hex_38.hex_58.Thm_RectangularKroneckerSharp_m4_zero_holes_from_2_and_3
-- name    : RectangularKroneckerSharp.m4_zero_holes_from_2_and_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:56:14.23102+00:00
-- url     : https://prove2.me/theorems/3858abae-1743-5ec3-9ad1-17ffc3d6114e
-- title:
--   M4 zero holes from 2 and 3: Complete zero-holes closure for `m = 4` (and `m = 3`):
-- statement:
--   Complete zero-holes closure for `m = 4` (and `m = 3`):
--       If an additive submonoid `S` contains `2` and `3`, then `S` contains EVERY `n >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.m4_zero_holes_from_2_and_3` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L383-L394

theorem RectangularKroneckerSharp.m4_zero_holes_from_2_and_3 (S : Nat → Prop)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (h2 : S 2) (h3 : S 3) :
    ∀ n, 2 ≤ n → S n := by sorry
