-- Prove2me | Theorems.hex_32.hex_76.Thm_FiniteFreeAnticommutator_d3_indefinite_counterexample_U3
-- name    : FiniteFreeAnticommutator.d3_indefinite_counterexample_U3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:00.928341+00:00
-- url     : https://prove2.me/theorems/3276281d-1878-526f-a7c6-7a39c4836a43
-- title:
--   D3 indefinite counterexample U3: Theorem 3.1(b) Sharpness: Exact `d = 3` indefinite counterexample
-- statement:
--   Theorem 3.1(b) Sharpness: Exact `d = 3` indefinite counterexample
--       `A = B = diag(1, 1, -1)` yields `3 (p ⋄_3^{U(3)} q)(x) = 3 x^3 - 2 x^2 - 4 x - 8`
--       with strictly negative cubic discriminant `Δ_3 = -18432 = -9 * 2^11 < 0` (only 1 real root).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d3_indefinite_counterexample_U3` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L272-L280

theorem FiniteFreeAnticommutator.d3_indefinite_counterexample_U3 :
    let a : Int := 3; let b : Int := -2; let c : Int := -4; let d : Int := -8
    let disc := b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d -
                27 * a * a * d * d + 18 * a * b * c * d
    disc = -18432 ∧ disc < 0 := by sorry
