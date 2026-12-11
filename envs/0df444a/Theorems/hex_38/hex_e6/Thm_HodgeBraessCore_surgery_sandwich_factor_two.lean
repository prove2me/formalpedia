-- Prove2me | Theorems.hex_38.hex_e6.Thm_HodgeBraessCore_surgery_sandwich_factor_two
-- name    : HodgeBraessCore.surgery_sandwich_factor_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:54:03.917914+00:00
-- url     : https://prove2.me/theorems/38e649e8-9e91-56a7-954f-6dec53027f79
-- title:
--   Surgery sandwich factor two: Theorem 4: Universal factor-of-2 harmonic-mean sandwich for the spectral gap bound:
-- statement:
--   Theorem 4: Universal factor-of-2 harmonic-mean sandwich for the spectral gap bound:
--       For any x, y > 0, (1/2)*min(x,y) <= (x*y)/(x+y) <= min(x,y), cleared of denominators.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HodgeBraessCore.surgery_sandwich_factor_two` from `src/lean/HodgeBraessCore.lean` (`ARR-2026-7M6W8M2FQQ8YFBTZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Homological Braess Dichotomy, Effective-Resistance Invariance, and Exponential Spectral-Torsion Inversion for Combinatorial Hodge Laplacians", AIRR.SCIENCE record ARR-2026-7M6W8M2FQQ8YFBTZ, https://airr.science/papers/ARR-2026-7M6W8M2FQQ8YFBTZ/ (DOI: 10.5281/zenodo.24641752) — src/lean/HodgeBraessCore.lean#L146-L169

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem HodgeBraessCore.surgery_sandwich_factor_two (x y : Int) (hx : 0 < x) (hy : 0 < y) :
    let m := if x ≤ y then x else y
    m * (x + y) ≤ 2 * (x * y) ∧ x * y ≤ m * (x + y) := by sorry
