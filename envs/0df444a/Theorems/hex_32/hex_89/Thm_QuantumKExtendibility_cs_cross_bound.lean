-- Prove2me | Theorems.hex_32.hex_89.Thm_QuantumKExtendibility_cs_cross_bound
-- name    : QuantumKExtendibility.cs_cross_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:27:46.002298+00:00
-- url     : https://prove2.me/theorems/32894f1b-8700-52ab-95af-d79b9b8dbf54
-- title:
--   Cs cross bound (ARR-2026-22A49K073S94EVV0)
-- statement:
--   Formalized theorem `QuantumKExtendibility.cs_cross_bound` from **Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separations, and Channel Thresholds** (`ARR-2026-22A49K073S94EVV0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L74-L90

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.cs_cross_bound (a : Int) :
    ∀ xs : List Int, 2 * a * listSum xs ≤ (xs.length : Int) * (a * a) + listSumSq xs := by sorry
