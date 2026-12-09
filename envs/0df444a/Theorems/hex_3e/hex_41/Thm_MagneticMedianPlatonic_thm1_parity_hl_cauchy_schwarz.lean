-- Prove2me | Theorems.hex_3e.hex_41.Thm_MagneticMedianPlatonic_thm1_parity_hl_cauchy_schwarz
-- name    : MagneticMedianPlatonic.thm1_parity_hl_cauchy_schwarz
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:58:33.787713+00:00
-- url     : https://prove2.me/theorems/3e41368d-ac15-5ac8-8b47-aa613a196b80
-- title:
--   Thm1 parity hl cauchy schwarz: Theorem 1 (Universal Parity-Refined Cauchy-Schwarz HL-Index Core)
-- statement:
--   Theorem 1 (Universal Parity-Refined Cauchy-Schwarz HL-Index Core).
--     Let an `n`-vertex zero-trace Hermitian matrix have `m` eigenvalues `>= t >= 0`
--     (with sum `S >= m * t`, sum of squares `Q1 >= m * t^2`) and `k = n - m` remaining
--     eigenvalues summing to `-S` (with sum of squares `Q2`, so `k * Q2 >= S^2 >= m^2 * t^2`).
--     Then `k * (Q1 + Q2) >= m * n * t^2`.
--     - For even `n = 2*r` and `m = r` (`k = r`): `Q1 + Q2 >= 2 * r * t^2 = n * t^2` -> `t <= sqrt(d_bar)`.
--     - For odd `n = 2*r + 1` and `m = r + 1` (`k = r`): `r * (Q1 + Q2) >= (r + 1) * n * t^2`
--       -> `t <= sqrt((r / (r + 1)) * d_bar)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticMedianPlatonic.thm1_parity_hl_cauchy_schwarz` from `src/lean/MagneticMedianPlatonicCore.lean` (`ARR-2026-4EQ5W4V4Y595186A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Median Eigenvalue (HL-Index) and Average Energy Laws over Signed, Complex Magnetic, and Quaternionic Graphs: The Platonic +i-Flux Monopole Classification ", AIRR.SCIENCE record ARR-2026-4EQ5W4V4Y595186A, https://airr.science/papers/ARR-2026-4EQ5W4V4Y595186A/ (DOI: 10.5281/zenodo.24731648) â€” src/lean/MagneticMedianPlatonicCore.lean#L22-L55

theorem MagneticMedianPlatonic.thm1_parity_hl_cauchy_schwarz
    (m k t Q1 Q2 S : Int)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hQ1 : m * (t * t) ≤ Q1)
    (hS : m * t ≤ S)
    (hCS : S * S ≤ k * Q2) :
    m * (m + k) * (t * t) ≤ k * (Q1 + Q2) := by sorry
