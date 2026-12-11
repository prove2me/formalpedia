-- Prove2me | Theorems.hex_46.hex_f7.Thm_QuantumEntanglementCatalysis_multicopy_2copy_beats_single_copy_strict
-- name    : QuantumEntanglementCatalysis.multicopy_2copy_beats_single_copy_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:35.866678+00:00
-- url     : https://prove2.me/theorems/46f7b532-6f8f-5369-97e5-ee87937581f1
-- title:
--   Multicopy 2copy beats single copy strict: Theorem 20 (Thm 6.1a): Exact 2-copy super-multiplicativity on d = 3, r = 2:
-- statement:
--   Theorem 20 (Thm 6.1a): Exact 2-copy super-multiplicativity on d = 3, r = 2:
--       P_max(p^{\otimes 2} -> q^{\otimes 2}) = (4*P_0 - P_0^2)/3 strictly beats P_0
--       itself (and hence P_0^2) for every P_0 = a/b in (0, 1), with exact surplus
--       (P_0 - P_0^2)/3 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.multicopy_2copy_beats_single_copy_strict` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L466-L478

theorem QuantumEntanglementCatalysis.multicopy_2copy_beats_single_copy_strict (a b : Int)
    (ha : 0 < a) (hlt : a < b) :
    (4 * a * b - a * a) - 3 * a * b = a * (b - a) ∧
    3 * a * b < 4 * a * b - a * a ∧
    3 * a * a < 3 * a * b := by sorry
