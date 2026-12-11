-- Prove2me | Theorems.hex_28.hex_a3.Thm_FiniteFreeAnticommutator_d3_bernstein_M_identity
-- name    : FiniteFreeAnticommutator.d3_bernstein_M_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:35:54.995698+00:00
-- url     : https://prove2.me/theorems/28a3fb70-fc56-5674-ab95-e2f0067ea0e9
-- title:
--   D3 bernstein M identity: Theorem 3.1(b) — Step 7 (Exact Positivity of the Middle Bernstein Coefficient `-M`)
-- statement:
--   Theorem 3.1(b) — Step 7 (Exact Positivity of the Middle Bernstein Coefficient `-M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d3_bernstein_M_identity` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L238-L248

theorem FiniteFreeAnticommutator.d3_bernstein_M_identity (x y : Int) :
    let ta := 1 + x
    let u  := 1 - y
    let negM := ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
                ta * (6 * u * u + 3) - u * u * u - 2 * u
    negM = (2 + (1 - y) * (1 - y)) * (x * x * x) +
           3 * y * (1 + y) * (x * x) +
           9 * (y * y) * x +
           (y * y) * (4 + y) := by sorry
