-- Prove2me | Theorems.hex_0b.hex_8f.Thm_QuantumEntanglementCatalysis_classical_zero_marginal_4block_doubling
-- name    : QuantumEntanglementCatalysis.classical_zero_marginal_4block_doubling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:05.343662+00:00
-- url     : https://prove2.me/theorems/0b8f455b-bb00-5835-91b0-660d8b9011ee
-- title:
--   Classical zero marginal 4block doubling: Theorem 16 (Thm 5.1a): Exact 4-block classical zero-marginal L^1 doubling:
-- statement:
--   Theorem 16 (Thm 5.1a): Exact 4-block classical zero-marginal L^1 doubling:
--       for ANY real matrix M with row-1 sum 0, col-1 sum 0, and total sum 0,
--       if M_{11} = a > 0, then the sums of the four disjoint blocks obey
--       S_11 = a, S_{1,>=2} = -a, S_{>=2,1} = -a, S_{>=2,>=2} = a,
--       forcing ||M||_1 >= |a| + |-a| + |-a| + |a| = 4*a (exact 2x factor over quantum 2*a).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.classical_zero_marginal_4block_doubling` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L404-L414

theorem QuantumEntanglementCatalysis.classical_zero_marginal_4block_doubling (a s12 s21 s22 : Int)
    (ha : 0 < a) (hrow1 : a + s12 = 0) (hcol1 : a + s21 = 0) (htot : a + s12 + s21 + s22 = 0) :
    s12 = -a ∧ s21 = -a ∧ s22 = a ∧
    a + (-s12) + (-s21) + s22 = 4 * a ∧
    2 * a < 4 * a := by sorry
