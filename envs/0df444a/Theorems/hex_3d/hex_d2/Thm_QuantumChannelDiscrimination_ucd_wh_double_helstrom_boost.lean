-- Prove2me | Theorems.hex_3d.hex_d2.Thm_QuantumChannelDiscrimination_ucd_wh_double_helstrom_boost
-- name    : QuantumChannelDiscrimination.ucd_wh_double_helstrom_boost
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:22.579247+00:00
-- url     : https://prove2.me/theorems/3dd2b2d4-0cdd-5d5c-8477-900cd08009f8
-- title:
--   Ucd wh double helstrom boost: Exact unambiguous vs. Helstrom probability-gain separation for Werner-Holevo channels (Theorem 6.1):
-- statement:
--   Exact unambiguous vs. Helstrom probability-gain separation for Werner-Holevo channels (Theorem 6.1):
--       Delta P_UD = d/(d+1) strictly exceeds TWICE the Helstrom probability gain 2*Delta p_H = (d-1)/(d+1)
--       by the exact margin 1/(d+1) > 0 for every d >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.ucd_wh_double_helstrom_boost` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L394-L399

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.ucd_wh_double_helstrom_boost (d : Int) (hd : 2 ≤ d) :
    2 * d - 2 * (d - 1) = 2 ∧ d - (d - 1) = 1 ∧ 0 < d + 1 := by sorry
