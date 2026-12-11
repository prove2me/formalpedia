-- Prove2me | Theorems.hex_45.hex_e3.Thm_QuantumChannelDiscrimination_depolarizing_vs_symplectic_bent_separation
-- name    : QuantumChannelDiscrimination.depolarizing_vs_symplectic_bent_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:16.116142+00:00
-- url     : https://prove2.me/theorems/45e305d0-9eed-5199-a964-9bba24a292da
-- title:
--   Depolarizing vs symplectic bent separation: Exact separation between symplectic-bent Pauli ratio (d+1)/2 and depolarizing ratio (d+1)/d (Theorem 5.1):
-- statement:
--   Exact separation between symplectic-bent Pauli ratio (d+1)/2 and depolarizing ratio (d+1)/d (Theorem 5.1):
--       (d+1)/2 - (d+1)/d = (d+1)*(d-2)/(2*d), equal at d = 2 and strictly positive for all d >= 3!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.depolarizing_vs_symplectic_bent_separation` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L386-L390

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.depolarizing_vs_symplectic_bent_separation (d : Int) :
    d * (d + 1) - 2 * (d + 1) = (d + 1) * (d - 2) := by sorry
