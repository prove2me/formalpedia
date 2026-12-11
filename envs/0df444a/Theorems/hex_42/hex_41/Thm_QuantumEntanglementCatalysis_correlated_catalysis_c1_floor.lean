-- Prove2me | Theorems.hex_42.hex_41.Thm_QuantumEntanglementCatalysis_correlated_catalysis_c1_floor
-- name    : QuantumEntanglementCatalysis.correlated_catalysis_c1_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:17.113356+00:00
-- url     : https://prove2.me/theorems/424107ce-5b77-593a-9209-5458331eae2a
-- title:
--   Correlated catalysis c1 floor: Theorem 15 (Thm 5.1a): Universal k-dimensional correlated-catalysis top-entry
-- statement:
--   Theorem 15 (Thm 5.1a): Universal k-dimensional correlated-catalysis top-entry
--       floor: since c_1 >= 1/k for every c in Delta_k^down, p_1 > q_1 forces
--       2*(p_1 - q_1)*c_1 >= 2*(p_1 - q_1)/k (quantum) and 4*(p_1 - q_1)*c_1 >= 4*(p_1 - q_1)/k
--       (classical).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.correlated_catalysis_c1_floor` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L388-L402

theorem QuantumEntanglementCatalysis.correlated_catalysis_c1_floor (k D p1 q1 c1 : Int)
    (hk : 1 ≤ k) (hD : 0 < D) (hpq : q1 < p1) (hc1 : D ≤ k * c1) :
    2 * (p1 - q1) * D ≤ k * (2 * (p1 - q1) * c1) ∧
    4 * (p1 - q1) * D ≤ k * (4 * (p1 - q1) * c1) ∧
    0 < k * (2 * (p1 - q1) * D) := by sorry
