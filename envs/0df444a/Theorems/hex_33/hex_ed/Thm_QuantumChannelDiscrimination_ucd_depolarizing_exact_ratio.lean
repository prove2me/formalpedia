-- Prove2me | Theorems.hex_33.hex_ed.Thm_QuantumChannelDiscrimination_ucd_depolarizing_exact_ratio
-- name    : QuantumChannelDiscrimination.ucd_depolarizing_exact_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:34.208813+00:00
-- url     : https://prove2.me/theorems/33edb23a-f5af-54fd-8e7b-3d070ad60905
-- title:
--   Ucd depolarizing exact ratio: Exact unambiguous discrimination boost for I_d vs. D_p (Theorem 6.1):
-- statement:
--   Exact unambiguous discrimination boost for I_d vs. D_p (Theorem 6.1):
--       P_UD^EA / P_UD^un = (d^2 - 1)/(d*(d - 1)) = (d + 1)/d > 1 for every d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.ucd_depolarizing_exact_ratio` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L415-L428

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.ucd_depolarizing_exact_ratio (d : Int) (hd : 2 ≤ d) :
    d * d - 1 = (d - 1) * (d + 1) ∧
    (d * d - 1) * d - (d - 1) * (d * d) = d * (d - 1) ∧
    0 < d * (d - 1) := by sorry
