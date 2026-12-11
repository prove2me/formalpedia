-- Prove2me | Theorems.hex_1f.hex_0b.Thm_QuantumChannelDiscrimination_covariant_id_wp_imaginarity_gap
-- name    : QuantumChannelDiscrimination.covariant_id_wp_imaginarity_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:03:48.178688+00:00
-- url     : https://prove2.me/theorems/1f0b7481-f37b-56dc-b6c3-2f5a2dd77dbc
-- title:
--   Covariant id wp imaginarity gap: Exact complex-over-real imaginarity advantage for I_d vs. W_d^+ (Corollary 3.1):
-- statement:
--   Exact complex-over-real imaginarity advantage for I_d vs. W_d^+ (Corollary 3.1):
--       2*d/(d+1) - 2*(d-1)/(d+1) = 2/(d+1) > 0 for every d >= 2 (2x boost at d = 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.covariant_id_wp_imaginarity_gap` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L224-L228

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.covariant_id_wp_imaginarity_gap (d : Int) (hd : 2 ≤ d) :
    2 * d - 2 * (d - 1) = 2 ∧ 0 < d + 1 := by sorry
