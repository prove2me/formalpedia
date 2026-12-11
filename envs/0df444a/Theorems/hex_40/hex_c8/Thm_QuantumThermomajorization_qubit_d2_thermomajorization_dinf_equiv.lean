-- Prove2me | Theorems.hex_40.hex_c8.Thm_QuantumThermomajorization_qubit_d2_thermomajorization_dinf_equiv
-- name    : QuantumThermomajorization.qubit_d2_thermomajorization_dinf_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:59.063842+00:00
-- url     : https://prove2.me/theorems/40c80c97-cfbd-56b3-8995-0c6d0de53276
-- title:
--   Qubit d2 thermomajorization dinf equiv: Theorem 16 (Thm 5.1a): Exact opposite-side qubit (d = 2) thermomajorization
-- statement:
--   Theorem 16 (Thm 5.1a): Exact opposite-side qubit (d = 2) thermomajorization
--       equivalence when q_1 < g_1 < p_1 (g_1 >= g_2 > 0, g_1 + g_2 = Z):
--       (i) L_g(p)(g_2) >= Z - q_1 iff g_1*(Z - q_1) <= g_2*p_1 (D_inf(p||g) >= D_inf(q||g));
--       (ii) whenever this holds, D_{-inf}(p||g) >= D_{-inf}(q||g) ((Z - p_1)*g_1 <= q_1*g_2)
--            follows automatically via g_2*(q_1*g_2 - (Z - p_1)*g_1)
--            = g_1*(p_1*g_2 - (Z - q_1)*g_1) + Z*(g_1 - g_2)*((Z - q_1) - g_2) >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.qubit_d2_thermomajorization_dinf_equiv` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L354-L378

theorem QuantumThermomajorization.qubit_d2_thermomajorization_dinf_equiv (g1 g2 Z p1 q1 : Int)
    (hg2 : 0 < g2) (h12 : g2 ≤ g1) (hsum : g1 + g2 = Z) (hq1 : q1 < g1) :
    g2 * (q1 * g2 - (Z - p1) * g1)
      = g1 * (p1 * g2 - (Z - q1) * g1) + Z * (g1 - g2) * ((Z - q1) - g2) ∧
    (g1 * (Z - q1) ≤ g2 * p1 → (Z - p1) * g1 ≤ q1 * g2) := by sorry
