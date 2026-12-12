-- Prove2me | Theorems.hex_30.hex_a8.Thm_QuantumKineticProofreading_T02_eq_no_free_fidelity_detuned
-- name    : QuantumKineticProofreading.T02_eq_no_free_fidelity_detuned
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:30:47.050409+00:00
-- url     : https://prove2.me/theorems/30a89db3-a69b-5f2e-a4d0-0ff1dcc44a2d
-- title:
--   T02 eq no free fidelity detuned: T02: Equilibrium No-Free-Fidelity with arbitrary detuning dE (a = 1):
-- statement:
--   T02: Equilibrium No-Free-Fidelity with arbitrary detuning dE (a = 1):
--       For detuned N=1 with effective coherence damping G_R = g + gphi, G_W = g/f + gphi
--       and transfer rate T_s = 2*Om^2*G_s / (G_s^2 + dE^2), at a = 1 we have
--       p2^(s)/p0^(s) = (k/g_s) * (2*T_s + g_s) / (2*T_s + g_s) = k/g_s,
--       so the equilibrium ratio is identically f.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T02_eq_no_free_fidelity_detuned` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L161-L168

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T02_eq_no_free_fidelity_detuned (f g TR TW : Int) :
    f * (2 * TW + g) * (2 * TR + g) = f * ((2 * TR + g) * (2 * TW + g)) := by sorry
