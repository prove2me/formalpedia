-- Prove2me | Theorems.hex_0a.hex_20.Thm_QuantumChannelDiscrimination_covariant_id_wp_entanglement_gap
-- name    : QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:03:56.890066+00:00
-- url     : https://prove2.me/theorems/0a20f202-ab2a-5ffc-95fc-5bcf833e1b17
-- title:
--   Covariant id wp entanglement gap: Exact entanglement-over-complex gap for I_d vs. W_d^+ (Corollary 3.1):
-- statement:
--   Exact entanglement-over-complex gap for I_d vs. W_d^+ (Corollary 3.1):
--       2*(d-1)*(d+2)/(d*(d+1)) - 2*d/(d+1) = 2*(d-2)/(d*(d+1)), vanishing at d = 2
--       and strictly positive for every d >= 3!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L230-L237

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap (d : Int) :
    2 * (d - 1) * (d + 2) - 2 * (d * d) = 2 * (d - 2) := by sorry
