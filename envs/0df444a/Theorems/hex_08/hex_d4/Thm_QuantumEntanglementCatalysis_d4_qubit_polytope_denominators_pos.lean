-- Prove2me | Theorems.hex_08.hex_d4.Thm_QuantumEntanglementCatalysis_d4_qubit_polytope_denominators_pos
-- name    : QuantumEntanglementCatalysis.d4_qubit_polytope_denominators_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:26:40.904988+00:00
-- url     : https://prove2.me/theorems/08d48abf-c174-54b4-a4a4-d98cb65d37ae
-- title:
--   D4 qubit polytope denominators pos: Theorem 10 (Thm 4.1a): Exact d = 4 qubit-catalysis endpoint denominator
-- statement:
--   Theorem 10 (Thm 4.1a): Exact d = 4 qubit-catalysis endpoint denominator
--       positivity: for every incomparable ordered pair p_1 < q_1, p_1 + p_2 > q_1 + q_2,
--       p_4 > q_4 >= 0 with p_1 >= p_4 and p_3 >= p_4, every fundamental denominator
--       q_1, q_1 - p_1, delta_2 = (p_1 + p_2) - (q_1 + q_2), and p_3 + p_4 - q_4 is strictly positive.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.d4_qubit_polytope_denominators_pos` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L274-L286

theorem QuantumEntanglementCatalysis.d4_qubit_polytope_denominators_pos (p1 p2 p3 p4 q1 q2 q3 q4 : Int)
    (hp14 : p4 ≤ p1) (hp34 : p4 ≤ p3) (hq4 : 0 ≤ q4) (h1 : p1 < q1)
    (h2 : q1 + q2 < p1 + p2) (h4 : q4 < p4) (hsum : p1 + p2 + p3 + p4 = q1 + q2 + q3 + q4) :
    0 < q1 ∧
    0 < q1 - p1 ∧
    0 < (p1 + p2) - (q1 + q2) ∧
    0 < p3 + p4 - q4 ∧
    (q3 + q4) - (p3 + p4) = (p1 + p2) - (q1 + q2) := by sorry
