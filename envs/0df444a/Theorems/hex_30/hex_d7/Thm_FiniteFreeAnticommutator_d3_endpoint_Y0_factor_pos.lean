-- Prove2me | Theorems.hex_30.hex_d7.Thm_FiniteFreeAnticommutator_d3_endpoint_Y0_factor_pos
-- name    : FiniteFreeAnticommutator.d3_endpoint_Y0_factor_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:37:13.182532+00:00
-- url     : https://prove2.me/theorems/30d79a90-cf43-5a64-a16f-1c17423eee41
-- title:
--   D3 endpoint Y0 factor pos: Theorem 3.1(b) — Step 5 (Endpoint `Y = 0` Strict Positivity Certificate):
-- statement:
--   Theorem 3.1(b) — Step 5 (Endpoint `Y = 0` Strict Positivity Certificate):
--       For `ta ≥ 1` and `-1 < u < 1`, `ta (3 - u^2) - 2 u = (ta - 1)(3 - u^2) + (1 - u)(3 + u) > 0`,
--       proving `u w - 3 ta V ≤ 0` along `w ∈ [0, V z_*]` and hence `A0 ≤ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d3_endpoint_Y0_factor_pos` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L199-L218

theorem FiniteFreeAnticommutator.d3_endpoint_Y0_factor_pos (ta u : Int) (hta : 1 ≤ ta) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    ta * (3 - u * u) - 2 * u = (ta - 1) * (3 - u * u) + (1 - u) * (3 + u) ∧
    0 ≤ ta * (3 - u * u) - 2 * u := by sorry
