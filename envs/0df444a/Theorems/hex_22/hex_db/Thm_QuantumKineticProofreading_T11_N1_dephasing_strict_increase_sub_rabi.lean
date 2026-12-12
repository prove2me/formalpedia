-- Prove2me | Theorems.hex_22.hex_db.Thm_QuantumKineticProofreading_T11_N1_dephasing_strict_increase_sub_rabi
-- name    : QuantumKineticProofreading.T11_N1_dephasing_strict_increase_sub_rabi
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:32:18.160383+00:00
-- url     : https://prove2.me/theorems/22db2ae3-6c03-5c32-8598-8cf30672ab7d
-- title:
--   T11 N1 dephasing strict increase sub rabi: T11: Strict global Zeno-dephasing increase of error in the sub-Rabi phase (4*Om^2*p < q*g^2)
-- statement:
--   T11: Strict global Zeno-dephasing increase of error in the sub-Rabi phase (4*Om^2*p < q*g^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T11_N1_dephasing_strict_increase_sub_rabi` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L324-L342

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T11_N1_dephasing_strict_increase_sub_rabi (p q Om g gphi1 gphi2 : Int)
    (hp : 0 < p) (hq : p < q) (hg : 0 < g) (hgp : gphi1 < gphi2)
    (hrabi : 4 * (Om * Om) * p < q * (g * g)) :
    n1DrivenNum p Om g gphi1 * n1DrivenDen p q Om g gphi2 <
    n1DrivenNum p Om g gphi2 * n1DrivenDen p q Om g gphi1 := by sorry
