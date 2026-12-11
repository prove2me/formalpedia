-- Prove2me | Theorems.hex_0c.hex_fa.Thm_FiniteFreeAnticommutator_d4_linear_interpolation_failure_discriminant
-- name    : FiniteFreeAnticommutator.d4_linear_interpolation_failure_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:43.450029+00:00
-- url     : https://prove2.me/theorems/0cfa9ed5-6f27-55d9-ab19-f7dcc09dc6ee
-- title:
--   D4 linear interpolation failure discriminant: Theorem 5.1(d): Exact failure of linear interpolation at `d = 4` on `(P_2, P_2)`:
-- statement:
--   Theorem 5.1(d): Exact failure of linear interpolation at `d = 4` on `(P_2, P_2)`:
--       `120 F_{1/2}(x) = 120 x^4 - 240 x^3 + 64 x^2 + 16 x + 1` has strictly negative
--       quartic discriminant `Δ_4 < 0`, certifying 2 real roots and 1 complex conjugate pair.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d4_linear_interpolation_failure_discriminant` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L370-L393

theorem FiniteFreeAnticommutator.d4_linear_interpolation_failure_discriminant :
    let a : Int := 120; let b : Int := -240; let c : Int := 64; let d : Int := 16; let e : Int := 1
    let disc4 :=
      256 * a * a * a * e * e * e
      - 192 * a * a * b * d * e * e
      - 128 * a * a * c * c * e * e
      + 144 * a * a * c * d * d * e
      - 27 * a * a * d * d * d * d
      + 144 * a * b * b * c * e * e
      - 6 * a * b * b * d * d * e
      - 80 * a * b * c * c * d * e
      + 18 * a * b * c * d * d * d
      + 16 * a * c * c * c * c * e
      - 4 * a * c * c * c * d * d
      - 27 * b * b * b * b * e * e
      + 18 * b * b * b * c * d * e
      - 4 * b * b * b * d * d * d
      - 4 * b * b * c * c * c * e
      + b * b * c * c * d * d
    disc4 < 0 := by sorry
