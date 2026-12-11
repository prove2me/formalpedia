-- Prove2me | Theorems.hex_0a.hex_1f.Thm_RectangularKroneckerSharp_flat_shifted_pole_gap_strict_gt_delta_circ
-- name    : RectangularKroneckerSharp.flat_shifted_pole_gap_strict_gt_delta_circ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:20.594575+00:00
-- url     : https://prove2.me/theorems/0a1f307d-2cd5-5647-a0ff-4d2b914dd8e8
-- title:
--   Flat shifted pole gap strict gt delta circ: **Strict Non-Zero Flat Shifted Pole-Gap Bounds (`m >= 5`, all `r in {1, 2, 3}`):**
-- statement:
--   **Strict Non-Zero Flat Shifted Pole-Gap Bounds (`m >= 5`, all `r in {1, 2, 3}`):**
--       Certifies the exact integer inequalities (using the TRUE AM-GM bound `m*(A*B*C)^(1/3) <= m*(A+B+C)/3`,
--       with zero exponent slippage!) guaranteeing `P(1) - (P(zeta*g_W) + dim W) > Delta_min^circ(m)` for
--       every non-zero flat `W` at every `zeta*g_0 not in K` for all `m >= 5`:
--         (i)   `r = 1` (`m >= 5`, `u >= 2`): `u * (m^2 - 2*m + u) > m^2 - 2*m + 2`;
--         (ii)  `r = 2` (`m >= 5`): `2*m^2 - 6*m + 2 > m^2 - 2*m + 2`;
--         (iii) `r = 3` concavity endpoint dominance (`m >= 4`): `(m - 1)*(m^2 - 3*m - 3) >= 2*m^2 - 8*m + 3`;
--         (iv)  `r = 3` (`m >= 6`): `2*m^2 - 8*m + 3 > m^2 - 2*m + 2`;
--         (v)   `r = 3` (`m = 5`, sole remaining triple `(4, 1)^3`): `25 - 3 > 17`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.flat_shifted_pole_gap_strict_gt_delta_circ` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L327-L360

theorem RectangularKroneckerSharp.flat_shifted_pole_gap_strict_gt_delta_circ (m u : Int) (hm : m ≥ 5) (hu : u ≥ 2) :
    m * m - 2 * m + 2 < u * (m * m - 2 * m + u) ∧
    m * m - 2 * m + 2 < 2 * (m * m) - 6 * m + 2 ∧
    2 * (m * m) - 8 * m + 3 ≤ (m - 1) * (m * m - 3 * m - 3) ∧
    (m ≥ 6 → m * m - 2 * m + 2 < 2 * (m * m) - 8 * m + 3) ∧
    (25 : Int) - 3 > 17 := by sorry
