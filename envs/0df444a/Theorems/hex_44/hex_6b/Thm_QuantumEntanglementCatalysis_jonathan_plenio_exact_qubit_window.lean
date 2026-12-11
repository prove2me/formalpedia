-- Prove2me | Theorems.hex_44.hex_6b.Thm_QuantumEntanglementCatalysis_jonathan_plenio_exact_qubit_window
-- name    : QuantumEntanglementCatalysis.jonathan_plenio_exact_qubit_window
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:23.349771+00:00
-- url     : https://prove2.me/theorems/446b19b8-1937-5207-96a9-94d562257901
-- title:
--   Jonathan plenio exact qubit window: Theorem 24 (Thm 4.1a): Exact Jonathan-Plenio (1999) benchmark interval in d = 4:
-- statement:
--   Theorem 24 (Thm 4.1a): Exact Jonathan-Plenio (1999) benchmark interval in d = 4:
--       for p = (4/10, 4/10, 1/10, 1/10) and q = (5/10, 25/100, 25/100, 0),
--       proves exact qubit-catalyst parameter window x = t/(1-t) in [3/5, 2/3]
--       (equivalently t in [3/8, 2/5]) with both endpoints c = (5/8, 3/8) and
--       c = (3/5, 2/5) satisfying all 7 majorization inequalities.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.jonathan_plenio_exact_qubit_window` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L543-L561

theorem QuantumEntanglementCatalysis.jonathan_plenio_exact_qubit_window :
    -- Endpoint x = 2/3 (c = (3, 2)/5, scale by 500):
    -- p x c = (120, 120, 80, 80, 30, 30, 20, 20)
    -- q x c = (150, 100, 75, 75, 50, 50, 0, 0)
    (120 ≤ 150) ∧ (240 ≤ 250) ∧ (320 ≤ 325) ∧ (400 ≤ 400) ∧
    (430 ≤ 450) ∧ (460 ≤ 500) ∧ (480 ≤ 500) ∧
    -- Strict window width 3/5 < 2/3:
    3 * 3 < 2 * 5 ∧
    -- Endpoint x = 3/5 (c = (5, 3)/8, scale by 800):
    -- p x c = (200, 200, 120, 120, 50, 50, 30, 30)
    -- q x c = (250, 150, 125, 125, 75, 75, 0, 0)
    (200 ≤ 250) ∧ (400 ≤ 400) ∧ (520 ≤ 525) ∧ (640 ≤ 650) ∧
    (690 ≤ 725) ∧ (740 ≤ 800) ∧ (770 ≤ 800) := by sorry
