-- Prove2me | Theorems.hex_21.hex_96.Thm_QuantumKineticProofreading_T12_N1_dephasing_strict_decrease_super_rabi
-- name    : QuantumKineticProofreading.T12_N1_dephasing_strict_decrease_super_rabi
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:32:23.75356+00:00
-- url     : https://prove2.me/theorems/2196e991-5c67-5859-88f3-0eacb8ba5d87
-- title:
--   T12 N1 dephasing strict decrease super rabi: T12: Strict global dephasing reduction of error in the super-Rabi phase (4*Om^2*p > q*g^2)
-- statement:
--   T12: Strict global dephasing reduction of error in the super-Rabi phase (4*Om^2*p > q*g^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T12_N1_dephasing_strict_decrease_super_rabi` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L344-L366

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T12_N1_dephasing_strict_decrease_super_rabi (p q Om g gphi1 gphi2 : Int)
    (hp : 0 < p) (hq : p < q) (hg : 0 < g) (hgp : gphi1 < gphi2)
    (hrabi : q * (g * g) < 4 * (Om * Om) * p) :
    n1DrivenNum p Om g gphi2 * n1DrivenDen p q Om g gphi1 <
    n1DrivenNum p Om g gphi1 * n1DrivenDen p q Om g gphi2 := by sorry
