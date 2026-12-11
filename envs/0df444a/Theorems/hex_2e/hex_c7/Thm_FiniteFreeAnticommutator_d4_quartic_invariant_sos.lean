-- Prove2me | Theorems.hex_2e.hex_c7.Thm_FiniteFreeAnticommutator_d4_quartic_invariant_sos
-- name    : FiniteFreeAnticommutator.d4_quartic_invariant_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:25.357604+00:00
-- url     : https://prove2.me/theorems/2ec7e2e9-e721-5732-8834-285fc130dfed
-- title:
--   D4 quartic invariant sos: Theorem 5.1(a): Exact sum-of-squares positivity of the quartic spectral invariant
-- statement:
--   Theorem 5.1(a): Exact sum-of-squares positivity of the quartic spectral invariant
--       `2 (s2^2 - 3 s1 s3 + 12 s4) = ((a1-a2)(a3-a4))^2 + ((a1-a3)(a2-a4))^2 + ((a1-a4)(a2-a3))^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d4_quartic_invariant_sos` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L326-L337

theorem FiniteFreeAnticommutator.d4_quartic_invariant_sos (a1 a2 a3 a4 : Int) :
    let s1 := a1 + a2 + a3 + a4
    let s2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    let s3 := a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4
    let s4 := a1 * a2 * a3 * a4
    let p1 := (a1 - a2) * (a3 - a4)
    let p2 := (a1 - a3) * (a2 - a4)
    let p3 := (a1 - a4) * (a2 - a3)
    2 * (s2 * s2 - 3 * s1 * s3 + 12 * s4) = p1 * p1 + p2 * p2 + p3 * p3 := by sorry
