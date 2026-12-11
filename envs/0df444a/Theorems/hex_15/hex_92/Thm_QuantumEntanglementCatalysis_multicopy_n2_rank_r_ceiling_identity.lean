-- Prove2me | Theorems.hex_15.hex_92.Thm_QuantumEntanglementCatalysis_multicopy_n2_rank_r_ceiling_identity
-- name    : QuantumEntanglementCatalysis.multicopy_n2_rank_r_ceiling_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:28:29.678931+00:00
-- url     : https://prove2.me/theorems/1592f146-4ca6-5080-ac12-c0685f9dd085
-- title:
--   Multicopy n2 rank r ceiling identity: Theorem 19 (Thm 6.1a): Exact n = 2 rank-r multi-copy probabilistic ceiling
-- statement:
--   Theorem 19 (Thm 6.1a): Exact n = 2 rank-r multi-copy probabilistic ceiling
--       (1 - (1 - ((r-1)/r)*P_0)^2) / (1 - 1/r^2) = (2*r*P_0 - (r-1)*P_0^2) / (r + 1),
--       verified algebraically for all r >= 2 and P_0 = a / b in (0, 1], strictly
--       monotone increasing in r for 0 < P_0 < 1 (exact increment 2*(b - a)/((r+1)*(r+2))).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.multicopy_n2_rank_r_ceiling_identity` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L451-L464

theorem QuantumEntanglementCatalysis.multicopy_n2_rank_r_ceiling_identity (r a b : Int)
    (hr : 2 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    (r * b) * (r * b) - (r * b - (r - 1) * a) * (r * b - (r - 1) * a)
      = (r - 1) * a * (2 * r * b - (r - 1) * a) ∧
    (2 * (r + 1) * b - r * a) * (r + 1) - (2 * r * b - (r - 1) * a) * (r + 2)
      = 2 * (b - a) ∧
    0 ≤ 2 * (b - a) ∧
    0 < (r - 1) * a := by sorry
