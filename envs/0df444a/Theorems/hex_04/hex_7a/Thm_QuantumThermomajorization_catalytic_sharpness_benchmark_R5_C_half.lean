-- Prove2me | Theorems.hex_04.hex_7a.Thm_QuantumThermomajorization_catalytic_sharpness_benchmark_R5_C_half
-- name    : QuantumThermomajorization.catalytic_sharpness_benchmark_R5_C_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:22:49.342577+00:00
-- url     : https://prove2.me/theorems/047a87d8-c9f5-519f-858e-89e1bb9ab7ac
-- title:
--   Catalytic sharpness benchmark R5 C half: Theorem 5 (Thm 2.1b): Rational arithmetic cross-check for the benchmark
-- statement:
--   Theorem 5 (Thm 2.1b): Rational arithmetic cross-check for the benchmark
--       non-degenerate qubit catalyst c = (1/2, 1/2), g_C = (9/10, 1/10) (R = 5, C_* = 1/2):
--       ceiling (5 - 1/2)/(1 + (1/2)*3) = 9/5 and matching branch limits at lam* = 4
--       (full Lorenz curve evaluation is verified in SymPy).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.catalytic_sharpness_benchmark_R5_C_half` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L131-L140

theorem QuantumThermomajorization.catalytic_sharpness_benchmark_R5_C_half :
    -- (5 - 1/2) / (1 + (1/2)*(5 - 2)) = (9/2) / (5/2) = 9/5:
    (2 * 5 - 1) * 5 = 9 * (2 + 3) ∧
    -- At lam = 4: (lam/C_* + 1)/(lam + 1) = (8 + 1)/5 = 9/5 and (lam + R)/(lam + 1) = 9/5:
    (4 * 2 + 1) = 9 ∧ (4 + 5) = 9 ∧ (4 + 1) = 5 := by sorry
