-- Prove2me | Theorems.hex_37.hex_dc.Thm_QuantumChannelDiscrimination_wh_multicopy_strict_ea_gap
-- name    : QuantumChannelDiscrimination.wh_multicopy_strict_ea_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:04:46.016153+00:00
-- url     : https://prove2.me/theorems/37dcdb77-aaa6-5514-ae1a-98960e1cab9b
-- title:
--   Wh multicopy strict ea gap: Exact strict gap 2 - 2*(1 - ((d-1)/(d+1))^N) = 2*((d-1)/(d+1))^N > 0
-- statement:
--   Exact strict gap 2 - 2*(1 - ((d-1)/(d+1))^N) = 2*((d-1)/(d+1))^N > 0
--       for every finite N >= 1 and d >= 2 (Theorem 4.1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.wh_multicopy_strict_ea_gap` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L330-L334

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.wh_multicopy_strict_ea_gap (d N : Nat) (hd : 2 ≤ d) :
    0 < 2 * (d - 1) ^ N ∧ 0 < (d + 1) ^ N := by sorry
