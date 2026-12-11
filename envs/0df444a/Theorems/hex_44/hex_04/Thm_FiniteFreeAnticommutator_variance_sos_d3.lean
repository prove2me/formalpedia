-- Prove2me | Theorems.hex_44.hex_04.Thm_FiniteFreeAnticommutator_variance_sos_d3
-- name    : FiniteFreeAnticommutator.variance_sos_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:34:42.449873+00:00
-- url     : https://prove2.me/theorems/4404a7df-b82b-5d5f-930e-665831b26298
-- title:
--   Variance sos d3: Theorem 2.1(b): Exact sum-of-squares decomposition of the degree-2 spectral
-- statement:
--   Theorem 2.1(b): Exact sum-of-squares decomposition of the degree-2 spectral
--       variance invariant `V_3(a1, a2, a3) = 2 s1^2 - 6 s2 = (a1-a2)^2 + (a1-a3)^2 + (a2-a3)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.variance_sos_d3` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L38-L45

theorem FiniteFreeAnticommutator.variance_sos_d3 (a1 a2 a3 : Int) :
    let s1 := a1 + a2 + a3
    let s2 := a1 * a2 + a1 * a3 + a2 * a3
    2 * (s1 * s1) - 6 * s2 =
      (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a2 - a3) * (a2 - a3) := by sorry
