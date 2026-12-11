-- Prove2me | Theorems.hex_05.hex_cd.Thm_QuantumChannelDiscrimination_covariant_id_wp_entanglement_gap_peak_d4_d5
-- name    : QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap_peak_d4_d5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:04:08.563662+00:00
-- url     : https://prove2.me/theorems/05cde45f-cf35-524b-a9e3-bdeae831777c
-- title:
--   Covariant id wp entanglement gap peak d4 d5: Exact global maximum of the entanglement gap 2*(d-2)/(d*(d+1)) <= 1/5 for ALL d >= 2,
-- statement:
--   Exact global maximum of the entanglement gap 2*(d-2)/(d*(d+1)) <= 1/5 for ALL d >= 2,
--       attained uniquely at the integer tie d in {4, 5} (Corollary 3.1):
--       d*(d + 1) - 10*(d - 2) = (d - 4)*(d - 5) >= 0 for EVERY integer d!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap_peak_d4_d5` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L239-L261

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap_peak_d4_d5 (d : Int) :
    d * (d + 1) - 10 * (d - 2) = (d - 4) * (d - 5) ∧
    0 ≤ (d - 4) * (d - 5) := by sorry
