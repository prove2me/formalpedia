-- Prove2me | Theorems.hex_43.hex_67.Thm_FiniteFreeAnticommutator_d4_U4_O4_P2_P2_four_real_roots
-- name    : FiniteFreeAnticommutator.d4_U4_O4_P2_P2_four_real_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:52.951578+00:00
-- url     : https://prove2.me/theorems/4367d4ab-6005-5808-94d8-b307fc548f7c
-- title:
--   D4 U4 O4 P2 P2 four real roots: Theorem 5.1(d) Companion: Both endpoints `U(4)` and `O(4)` on `(P_2, P_2)` satisfy
-- statement:
--   Theorem 5.1(d) Companion: Both endpoints `U(4)` and `O(4)` on `(P_2, P_2)` satisfy
--       the exact quartic all-real-roots criterion (`Δ_4 > 0`, `P < 0`, `D < 0`),
--       certifying 4 distinct real roots.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d4_U4_O4_P2_P2_four_real_roots` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L395-L419

theorem FiniteFreeAnticommutator.d4_U4_O4_P2_P2_four_real_roots :
    let aU : Int := 60; let bU : Int := -120; let cU : Int := 24; let dU : Int := 16; let eU : Int := 1
    let discU :=
      256 * aU^3 * eU^3 - 192 * aU^2 * bU * dU * eU^2 - 128 * aU^2 * cU^2 * eU^2
      + 144 * aU^2 * cU * dU^2 * eU - 27 * aU^2 * dU^4 + 144 * aU * bU^2 * cU * eU^2
      - 6 * aU * bU^2 * dU^2 * eU - 80 * aU * bU * cU^2 * dU * eU + 18 * aU * bU * cU * dU^3
      + 16 * aU * cU^4 * eU - 4 * aU * cU^3 * dU^2 - 27 * bU^4 * eU^2
      + 18 * bU^3 * cU * dU * eU - 4 * bU^3 * dU^3 - 4 * bU^2 * cU^3 * eU + bU^2 * cU^2 * dU^2
    let pU := 8 * aU * cU - 3 * bU^2
    let dU_aux := 64 * aU^3 * eU - 16 * aU^2 * cU^2 + 16 * aU * bU^2 * cU - 16 * aU^2 * bU * dU - 3 * bU^4
    let aO : Int := 90; let bO : Int := -180; let cO : Int := 40; let dO : Int := 20; let eO : Int := 1
    let discO :=
      256 * aO^3 * eO^3 - 192 * aO^2 * bO * dO * eO^2 - 128 * aO^2 * cO^2 * eO^2
      + 144 * aO^2 * cO * dO^2 * eO - 27 * aO^2 * dO^4 + 144 * aO * bO^2 * cO * eO^2
      - 6 * aO * bO^2 * dO^2 * eO - 80 * aO * bO * cO^2 * dO * eO + 18 * aO * bO * cO * dO^3
      + 16 * aO * cO^4 * eO - 4 * aO * cO^3 * dO^2 - 27 * bO^4 * eO^2
      + 18 * bO^3 * cO * dO * eO - 4 * bO^3 * dO^3 - 4 * bO^2 * cO^3 * eO + bO^2 * cO^2 * dO^2
    let pO := 8 * aO * cO - 3 * bO^2
    let dO_aux := 64 * aO^3 * eO - 16 * aO^2 * cO^2 + 16 * aO * bO^2 * cO - 16 * aO^2 * bO * dO - 3 * bO^4
    discU > 0 ∧ pU < 0 ∧ dU_aux < 0 ∧
    discO > 0 ∧ pO < 0 ∧ dO_aux < 0 := by sorry
