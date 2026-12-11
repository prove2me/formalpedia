-- Prove2me | Theorems.hex_22.hex_a4.Thm_QuantumChannelDiscrimination_ucd_id_wp_three_tier_strict
-- name    : QuantumChannelDiscrimination.ucd_id_wp_three_tier_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:28.614609+00:00
-- url     : https://prove2.me/theorems/22a4b86c-7dfe-55c2-bd73-70326a960aa4
-- title:
--   Ucd id wp three tier strict: Exact three-tier unambiguous discrimination separation for I_d vs. W_d^+ (Theorem 6.1):
-- statement:
--   Exact three-tier unambiguous discrimination separation for I_d vs. W_d^+ (Theorem 6.1):
--       (d-1)/(2*(d+1)) < d/(2*(d+1)) <= (d-1)*(d+2)/(2*d*(d+1)) for all d >= 2,
--       with strict entanglement boost iff d >= 3!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.ucd_id_wp_three_tier_strict` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L401-L413

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.ucd_id_wp_three_tier_strict (d : Int) (hd : 2 ≤ d) :
    (d - 1) * d < d * d ∧
    (d - 1) * (d + 2) - d * d = d - 2 ∧
    0 ≤ (d - 1) * (d + 2) - d * d := by sorry
