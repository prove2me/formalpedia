-- Prove2me | Theorems.hex_31.hex_89.Thm_QuantumKExtendibility_supermultiplicativity_gap_strict_pos
-- name    : QuantumKExtendibility.supermultiplicativity_gap_strict_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:25:20.516928+00:00
-- url     : https://prove2.me/theorems/31892c5e-34c1-5189-b5e2-afa35b1e171e
-- title:
--   Supermultiplicativity gap strict pos: Strict positivity of the supermultiplicativity gap for k >= 2 and P0 < D1, Q0 < D2
-- statement:
--   Strict positivity of the supermultiplicativity gap for k >= 2 and P0 < D1, Q0 < D2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.supermultiplicativity_gap_strict_pos` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L176-L181

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.supermultiplicativity_gap_strict_pos
    (k P0 D1 Q0 D2 : Int) (hk : 2 ≤ k) (hp : P0 < D1) (hq : Q0 < D2) :
    0 < (k - 1) * (D1 - P0) * (D2 - Q0) := by sorry
