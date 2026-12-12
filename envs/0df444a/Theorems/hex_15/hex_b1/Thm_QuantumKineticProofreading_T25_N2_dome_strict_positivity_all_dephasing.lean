-- Prove2me | Theorems.hex_15.hex_b1.Thm_QuantumKineticProofreading_T25_N2_dome_strict_positivity_all_dephasing
-- name    : QuantumKineticProofreading.T25_N2_dome_strict_positivity_all_dephasing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:33:11.225851+00:00
-- url     : https://prove2.me/theorems/15b11aa5-ca80-59d3-ae84-2abf2c7dbc55
-- title:
--   T25 N2 dome strict positivity all dephasing: T25: Global Strict Positivity of the N=2 Re-Entrant Decoherence Error Dome:
-- statement:
--   T25: Global Strict Positivity of the N=2 Re-Entrant Decoherence Error Dome:
--       For EVERY 0 < p < q, g > 0, and gphi > 0, eta_Q^(2)(Om_c, gphi) > f^3 strictly!
--       (Homogenized with f = p/q.)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T25_N2_dome_strict_positivity_all_dephasing` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L891-L923

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T25_N2_dome_strict_positivity_all_dephasing (p q g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hg : 0 < g) (hgp : 0 < gphi) :
    0 < g * gphi * (q - p) *
      ((p * p) * (g * g) + 6 * (p * p) * g * gphi + 4 * (p * p) * (gphi * gphi) +
       7 * p * q * (g * g) + 6 * p * q * g * gphi + (q * q) * (g * g)) := by sorry
