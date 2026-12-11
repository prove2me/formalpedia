-- Prove2me | Theorems.hex_23.hex_26.Thm_QuantumKExtendibility_listSumSq_cons
-- name    : QuantumKExtendibility.listSumSq_cons
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:24:41.458109+00:00
-- url     : https://prove2.me/theorems/2326dd4b-0a1c-5832-b0d2-1e087c4ef3ef
-- title:
--   List Sum Sq cons (ARR-2026-22A49K073S94EVV0)
-- statement:
--   Formalized theorem `QuantumKExtendibility.listSumSq_cons` from **Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separations, and Channel Thresholds** (`ARR-2026-22A49K073S94EVV0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L40-L55

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.listSumSq_cons (a : Int) (xs : List Int) :
    listSumSq (a :: xs) = a * a + listSumSq xs := by sorry
