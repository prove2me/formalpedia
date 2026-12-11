-- Prove2me | Theorems.hex_37.hex_20.Thm_QuantumThermomajorization_gpm_coherence_boundary_intersection
-- name    : QuantumThermomajorization.gpm_coherence_boundary_intersection
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:23:18.870633+00:00
-- url     : https://prove2.me/theorems/37208a59-961a-507f-abb7-83c46786ff92
-- title:
--   Gpm coherence boundary intersection: Theorem 13 (Thm 4.1a): Exact linear intersection x* = g_a*(M - g_b)/(g_a - g_b),
-- statement:
--   Theorem 13 (Thm 4.1a): Exact linear intersection x* = g_a*(M - g_b)/(g_a - g_b),
--       y* = g_b*(g_a - M)/(g_a - g_b) on the boundary x + y = M: proves x* + y* = M,
--       x* in [0, g_a], y* in [0, g_b], and exact balance x* * y* = (g_a - x*)*(g_b - y*).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.gpm_coherence_boundary_intersection` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L280-L300

theorem QuantumThermomajorization.gpm_coherence_boundary_intersection (ga gb M : Int)
    (hgb : 0 < gb) (hgt : gb < ga) (hMlo : gb ≤ M) (hMhi : M ≤ ga) :
    let d := ga - gb
    let xn := ga * (M - gb)
    let yn := gb * (ga - M)
    0 < d ∧
    xn + yn = M * d ∧
    0 ≤ xn ∧ xn ≤ ga * d ∧
    0 ≤ yn ∧ yn ≤ gb * d ∧
    xn * yn = (ga * d - xn) * (gb * d - yn) := by sorry
