-- Prove2me | Theorems.hex_1a.hex_5a.Thm_QuantumCoherenceGeometry_mio_d5_variance_negative_discriminant
-- name    : QuantumCoherenceGeometry.mio_d5_variance_negative_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:07.449342+00:00
-- url     : https://prove2.me/theorems/1a5adbbc-ee71-57c0-8662-7b8f5d5a1f5b
-- title:
--   Mio d5 variance negative discriminant: Theorem 4 (Thm 2.1a): Exact SOS negative-discriminant certificate proving
-- statement:
--   Theorem 4 (Thm 2.1a): Exact SOS negative-discriminant certificate proving
--       the d = 5 MIO odd-parity ceiling 4/sqrt(5) for ALL m in Delta_5 and ALL t >= 0:
--       96*(600*x^2 - 85*x*z + 4*z^2) = (240*x - 17*z)^2 + 95*z^2 > 0 for all z > 0
--       (discriminant = -2375 < 0), ensuring F(x, t) <= 16/5 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.mio_d5_variance_negative_discriminant` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L75-L87

theorem QuantumCoherenceGeometry.mio_d5_variance_negative_discriminant (x z : Int) (hz : 0 < z) :
    96 * (600 * (x * x) - 85 * x * z + 4 * (z * z))
      = (240 * x - 17 * z) * (240 * x - 17 * z) + 95 * (z * z) ∧
    0 < 600 * (x * x) - 85 * x * z + 4 * (z * z) := by sorry
