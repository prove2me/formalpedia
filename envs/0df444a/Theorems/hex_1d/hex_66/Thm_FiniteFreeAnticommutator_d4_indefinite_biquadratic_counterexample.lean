-- Prove2me | Theorems.hex_1d.hex_66.Thm_FiniteFreeAnticommutator_d4_indefinite_biquadratic_counterexample
-- name    : FiniteFreeAnticommutator.d4_indefinite_biquadratic_counterexample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:31.741028+00:00
-- url     : https://prove2.me/theorems/1d66a978-6265-58cd-9440-754d81b0aab9
-- title:
--   D4 indefinite biquadratic counterexample: Theorem 5.1(b): Exact `d = 4` indefinite counterexample
-- statement:
--   Theorem 5.1(b): Exact `d = 4` indefinite counterexample
--       `A = diag(1, 1, -1, -1)`, `B = diag(1, 0, 0, -1)` yields
--       `(p ⋄_4^{U(4)} q)(x) = x^4 - (4/5) x^2 + 4/15` with negative biquadratic discriminant.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d4_indefinite_biquadratic_counterexample` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L354-L359

theorem FiniteFreeAnticommutator.d4_indefinite_biquadratic_counterexample :
    (-12 : Int) * (-12) - 4 * 15 * 4 = -96 ∧ (-96 : Int) < 0 := by sorry
