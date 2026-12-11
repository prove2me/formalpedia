-- Prove2me | Theorems.hex_24.hex_9c.Thm_RectangularKroneckerSharp_monoid_zero_holes_above_d
-- name    : RectangularKroneckerSharp.monoid_zero_holes_above_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:26.858886+00:00
-- url     : https://prove2.me/theorems/249cedbf-39e8-57d0-a0bf-2e4cc5ab975e
-- title:
--   Monoid zero holes above d
-- statement:
--   ============================================================ 4. Constructive Frobenius-Sylvester Zero-Holes Theorem & m = 4 Resolution ============================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.monoid_zero_holes_above_d` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L366-L381

theorem RectangularKroneckerSharp.monoid_zero_holes_above_d (S : Nat → Prop) (d : Nat) (hd : d ≥ 1)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (hwin : ∀ r, d ≤ r → r < 2 * d → S r) :
    ∀ n, d ≤ n → S n := by sorry
