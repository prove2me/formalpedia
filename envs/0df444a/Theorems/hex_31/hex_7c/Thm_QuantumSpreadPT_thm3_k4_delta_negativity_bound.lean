-- Prove2me | Theorems.hex_31.hex_7c.Thm_QuantumSpreadPT_thm3_k4_delta_negativity_bound
-- name    : QuantumSpreadPT.thm3_k4_delta_negativity_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:02:12.662987+00:00
-- url     : https://prove2.me/theorems/317c15b7-bbe9-59bf-9760-42a64e237e91
-- title:
--   Thm3 k4 delta negativity bound: Theorem 3: Strict negativity of the scaled asymmetric `delta^2` bracket in `c_0 + c_1^2/16`
-- statement:
--   Theorem 3: Strict negativity of the scaled asymmetric `delta^2` bracket in `c_0 + c_1^2/16`
--       whenever `t^2 in [5.8, 6.0]` (`T in [58, 60]`) and `delta^2 in [0, 0.1]` (`D in [0, 1]`):
--       `10*(T^2 - 80*T + 300) + (20*T - 300)*D + 10*D^2 < 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSpreadPT.thm3_k4_delta_negativity_bound` from `src/lean/QuantumSpreadPhaseTransitionCore.lean` (`ARR-2026-4R1WQXW64A9RJV71`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H", AIRR.SCIENCE record ARR-2026-4R1WQXW64A9RJV71, https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/ â€” src/lean/QuantumSpreadPhaseTransitionCore.lean#L129-L142

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem QuantumSpreadPT.thm3_k4_delta_negativity_bound (T D : Int)
    (hT1 : 58 ≤ T) (hT2 : T ≤ 60) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    10 * (T * T - 80 * T + 300) + (20 * T - 300) * D + 10 * D * D < 0 := by sorry
